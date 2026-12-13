import OptimalConvergenceRates.StretchedExponentialConvergence.FourierDerivativeBounds
import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylorMatrix
import OptimalConvergenceRates.StretchedExponentialConvergence.LocalFactorJets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Explicit coordinate jets of integrated Hessian coefficients

Hessian entries of finite Fourier sums acquire two angular-frequency factors.
The segment integral preserves their coordinate derivative base.
-/

open Finset Set MeasureTheory
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

theorem fderiv_realFourierSum_apply (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (y v : Fin n → ℝ) :
    fderiv ℝ (realFourierSum s c) y v =
      realFourierSum s (fun ω ↦ c ω * ((angularFrequency ω v : ℂ) * Complex.I)) y := by
  have hsmooth := (contDiff_realFourierSum s c 1).differentiable (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hcomp := (hsmooth (y + 0 • v)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hfourier := hasDerivAt_realFourierSum_line s c y v 0
  simpa only [zero_smul, add_zero] using hcomp.unique hfourier

theorem hessianMatrix_realFourierSum (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (y : Fin n → ℝ) (i j : Fin n) :
    hessianMatrix (realFourierSum s c) y i j =
      realFourierSum s (fun ω ↦
        (c ω * ((angularFrequency ω (Pi.single j 1) : ℂ) * Complex.I)) *
          ((angularFrequency ω (Pi.single i 1) : ℂ) * Complex.I)) y := by
  have hfd : Differentiable ℝ (fderiv ℝ (realFourierSum s c)) :=
    ((contDiff_realFourierSum s c 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1)).const_add y
  have hcomp := ((hfd (y + 0 • Pi.single i 1)).hasFDerivAt.comp_hasDerivAt 0 hline).clm_apply
    (hasDerivAt_const (0 : ℝ) (Pi.single j 1))
  simp only [Function.comp_apply] at hcomp
  have heq : (fun t : ℝ ↦ fderiv ℝ (realFourierSum s c) (y + t • Pi.single i 1)
      (Pi.single j 1)) = fun t ↦
      realFourierSum s (fun ω ↦ c ω * ((angularFrequency ω (Pi.single j 1) : ℂ) * Complex.I))
        (y + t • Pi.single i 1) :=
    funext fun t ↦ fderiv_realFourierSum_apply s c _ _
  rw [heq] at hcomp
  have hfourier := hasDerivAt_realFourierSum_line s
    (fun ω ↦ c ω * ((angularFrequency ω (Pi.single j 1) : ℂ) * Complex.I))
    y (Pi.single i 1) 0
  simpa only [hessianMatrix_apply, zero_smul, add_zero, map_zero, zero_add] using
    hcomp.unique hfourier

/-- Differentiating a scalar parameter integral on the fixed unit interval. -/
theorem hasDerivAt_unitIntegral {F F' : ℝ → ℝ → ℝ} {M : ℝ}
    (hcont : ∀ t, Continuous (F t)) (hcont' : ∀ t, Continuous (F' t))
    (hderiv : ∀ t u, HasDerivAt (fun a ↦ F a u) (F' t u) t)
    (hbound : ∀ t u, u ∈ Icc (0 : ℝ) 1 → |F' t u| ≤ M) (t : ℝ) :
    HasDerivAt (fun a ↦ ∫ u in Icc (0 : ℝ) 1, F a u)
      (∫ u in Icc (0 : ℝ) 1, F' t u) t := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (s := univ) (bound := fun _ ↦ M)
    (Filter.univ_mem)
    (Filter.Eventually.of_forall fun a ↦ (hcont a).aestronglyMeasurable)
    ((hcont t).continuousOn.integrableOn_Icc)
    ((hcont' t).aestronglyMeasurable) ?_ (integrable_const M) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact fun a ha ↦ by simpa only [Real.norm_eq_abs] using hbound a u hu
  · exact Filter.Eventually.of_forall fun u a ha ↦ hderiv a u

/-- An explicit derivative family commutes with the fixed unit-interval integral. -/
theorem iteratedDeriv_unitIntegral {F : ℕ → ℝ → ℝ → ℝ} {M : ℕ → ℝ}
    (hcont : ∀ k t, Continuous (F k t))
    (hderiv : ∀ k t u, HasDerivAt (fun a ↦ F k a u) (F (k + 1) t u) t)
    (hbound : ∀ k t u, u ∈ Icc (0 : ℝ) 1 → |F k t u| ≤ M k)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun a ↦ ∫ u in Icc (0 : ℝ) 1, F 0 a u) t =
      ∫ u in Icc (0 : ℝ) 1, F k t u := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun a ↦ ∫ u in Icc (0 : ℝ) 1, F 0 a u) =
          fun a ↦ ∫ u in Icc (0 : ℝ) 1, F k a u := funext fun a ↦ ih a
      rw [heq]
      exact (hasDerivAt_unitIntegral (hcont k) (hcont (k + 1)) (hderiv k)
        (hbound (k + 1)) t).deriv

theorem angularFrequency_smul (ω : Fin n → ℤ) (u : ℝ) (v : Fin n → ℝ) :
    angularFrequency ω (u • v) = u * angularFrequency ω v := by
  simpa [angularFrequency] using angularFrequency_add_smul ω 0 v u

/-- The explicit order-`k` integrand for a scalar line through a segment integral. -/
def weightedFourierJet (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (z v w : Fin n → ℝ) (k : ℕ) (t u : ℝ) : ℝ :=
  (1 - u) * realFourierSum s
    (fun ω ↦ c ω * ((angularFrequency ω (u • w) : ℂ) * Complex.I) ^ k)
    (z + u • v + t • (u • w))

theorem continuous_weightedFourierJet (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    Continuous (weightedFourierJet s c z v w k t) := by
  unfold weightedFourierJet realFourierSum realFourierTerm
  simp only [angularFrequency_smul]
  have hc : ∀ ω,
      Continuous (fun u : ℝ ↦ realFourierCharacter ω (z + u • v + t • (u • w))) :=
    fun ω ↦ (contDiff_realFourierCharacter ω 0).continuous.comp (by fun_prop)
  fun_prop

theorem hasDerivAt_weightedFourierJet (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ) (k : ℕ) (t u : ℝ) :
    HasDerivAt (fun a ↦ weightedFourierJet s c z v w k a u)
      (weightedFourierJet s c z v w (k + 1) t u) t := by
  have h := (hasDerivAt_realFourierSum_line s
    (fun ω ↦ c ω * ((angularFrequency ω (u • w) : ℂ) * Complex.I) ^ k)
    (z + u • v) (u • w) t).const_mul (1 - u)
  simpa only [weightedFourierJet, pow_succ, mul_assoc] using h

theorem abs_weightedFourierJet_le (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω w| ≤ R)
    (k : ℕ) (t u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    |weightedFourierJet s c z v w k t u| ≤ U * R ^ k := by
  have hfreq' : ∀ ω ∈ s, |angularFrequency ω (u • w)| ≤ R := by
    intro ω hω
    rw [angularFrequency_smul, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left (hfreq ω hω) hu.1).trans
      (mul_le_of_le_one_left hR hu.2)
  unfold weightedFourierJet
  rw [abs_mul, ← iteratedDeriv_realFourierSum_line]
  have hjet := (abs_iteratedDeriv_realFourierSum_line_le s c (z + u • v) (u • w)
    hR hfreq' k t).trans (mul_le_mul_of_nonneg_right hbudget (pow_nonneg hR k))
  calc
    _ ≤ |1 - u| * (U * R ^ k) := mul_le_mul_of_nonneg_left hjet (abs_nonneg _)
    _ ≤ U * R ^ k := mul_le_of_le_one_left (mul_nonneg hU (pow_nonneg hR k))
      (by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1])

/-- A weighted segment integral of a finite Fourier sum. -/
def weightedFourierIntegral (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (z v : Fin n → ℝ) : ℝ :=
  ∫ u in Icc (0 : ℝ) 1, (1 - u) * realFourierSum s c (z + u • v)

theorem weightedFourierIntegral_line_eq (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ) (t : ℝ) :
    weightedFourierIntegral s c z (v + t • w) =
      ∫ u in Icc (0 : ℝ) 1, weightedFourierJet s c z v w 0 t u := by
  unfold weightedFourierIntegral weightedFourierJet
  simp only [pow_zero, mul_one]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  apply congrArg (fun y ↦ (1 - u) * realFourierSum s c y)
  module

theorem iteratedDeriv_weightedFourierIntegral_line
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω w| ≤ R) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun a ↦ weightedFourierIntegral s c z (v + a • w)) t =
      ∫ u in Icc (0 : ℝ) 1, weightedFourierJet s c z v w k t u := by
  simp_rw [weightedFourierIntegral_line_eq]
  exact iteratedDeriv_unitIntegral
    (continuous_weightedFourierJet s c z v w) (hasDerivAt_weightedFourierJet s c z v w)
    (abs_weightedFourierJet_le s c z v w hU hR hbudget hfreq) k t

theorem abs_iteratedDeriv_weightedFourierIntegral_line_le
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω w| ≤ R) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun a ↦ weightedFourierIntegral s c z (v + a • w)) t| ≤
      U * R ^ k := by
  rw [iteratedDeriv_weightedFourierIntegral_line s c z v w hU hR hbudget hfreq]
  have hb : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖weightedFourierJet s c z v w k t u‖ ≤ U * R ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact abs_weightedFourierJet_le s c z v w hU hR hbudget hfreq k t u hu
  simpa only [Real.norm_eq_abs, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one,
    mul_one] using norm_setIntegral_le_of_norm_le_const_ae (by simp) hb

theorem contDiff_weightedFourierIntegral_line
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω w| ≤ R) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun a : ℝ ↦ weightedFourierIntegral s c z (v + a • w)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k hk
  have heq : iteratedDeriv k (fun a ↦ weightedFourierIntegral s c z (v + a • w)) =
      fun a ↦ ∫ u in Icc (0 : ℝ) 1, weightedFourierJet s c z v w k a u :=
    funext fun a ↦ iteratedDeriv_weightedFourierIntegral_line s c z v w hU hR hbudget hfreq k a
  rw [heq]
  intro t
  exact (hasDerivAt_unitIntegral (continuous_weightedFourierJet s c z v w k)
    (continuous_weightedFourierJet s c z v w (k + 1))
    (hasDerivAt_weightedFourierJet s c z v w k)
    (abs_weightedFourierJet_le s c z v w hU hR hbudget hfreq (k + 1)) t).differentiableAt

theorem weightedFourierIntegral_line_hasGevreyDerivBoundAt
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v w : Fin n → ℝ)
    {η U R : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω w| ≤ R) (t : ℝ) :
    HasGevreyDerivBoundAt (fun a ↦ weightedFourierIntegral s c z (v + a • w)) t η U R := by
  refine ⟨(contDiff_weightedFourierIntegral_line s c z v w hU hR hbudget hfreq).contDiffAt,
    fun k ↦ ?_⟩
  apply (abs_iteratedDeriv_weightedFourierIntegral_line_le s c z v w hU hR hbudget hfreq k t).trans
  exact le_mul_of_one_le_right (mul_nonneg hU (pow_nonneg hR k)) (one_le_gevreyWeight hη k)

/-- The two frequency factors of a Hessian entry. -/
def hessianFourierCoefficients (c : (Fin n → ℤ) → ℂ)
    (i j : Fin n) (ω : Fin n → ℤ) : ℂ :=
  (c ω * ((angularFrequency ω (Pi.single j 1) : ℂ) * Complex.I)) *
    ((angularFrequency ω (Pi.single i 1) : ℂ) * Complex.I)

theorem hessianFourierCoefficients_budget (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hfreq : ∀ ω ∈ s, ∀ i, |angularFrequency ω (Pi.single i 1)| ≤ R) (i j : Fin n) :
    (∑ ω ∈ s, ‖hessianFourierCoefficients c i j ω‖) ≤
      (∑ ω ∈ s, ‖c ω‖) * R ^ 2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro ω hω
  simp only [hessianFourierCoefficients, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, pow_two]
  calc
    _ ≤ (‖c ω‖ * R) * R := mul_le_mul
      (mul_le_mul_of_nonneg_left (hfreq ω hω j) (norm_nonneg _)) (hfreq ω hω i)
      (abs_nonneg _) (mul_nonneg (norm_nonneg _) hR)
    _ = _ := by ring

theorem integratedHessianMatrix_realFourierSum (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v : Fin n → ℝ) (i j : Fin n) :
    integratedHessianMatrix (realFourierSum s c) z v i j =
      weightedFourierIntegral s (hessianFourierCoefficients c i j) z v := by
  rw [integratedHessianMatrix_apply (contDiff_realFourierSum s c 2)]
  simp only [hessianMatrix_realFourierSum, weightedFourierIntegral]
  rfl

theorem integratedHessianMatrix_realFourierSum_coordinate_hasGevreyDerivBoundAt
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v : Fin n → ℝ)
    {η U R : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, ∀ i, |angularFrequency ω (Pi.single i 1)| ≤ R)
    (i j l : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt
      (fun a ↦ integratedHessianMatrix (realFourierSum s c) z (v + a • Pi.single l 1) i j)
      t η (U * R ^ 2) R := by
  simp_rw [integratedHessianMatrix_realFourierSum]
  apply weightedFourierIntegral_line_hasGevreyDerivBoundAt s _ z v _ hη
    (mul_nonneg hU (sq_nonneg R)) hR
  · exact (hessianFourierCoefficients_budget s c hR hfreq i j).trans
      (mul_le_mul_of_nonneg_right hbudget (sq_nonneg R))
  · exact fun ω hω ↦ hfreq ω hω l

theorem abs_iteratedDeriv_hessianMatrix_realFourierSum_coordinate_le
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (v : Fin n → ℝ)
    {U R : ℝ} (_hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, ∀ i, |angularFrequency ω (Pi.single i 1)| ≤ R)
    (i j l : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k
      (fun a ↦ hessianMatrix (realFourierSum s c) (v + a • Pi.single l 1) i j) t| ≤
      U * R ^ (k + 2) := by
  simp_rw [hessianMatrix_realFourierSum]
  have hb := (hessianFourierCoefficients_budget s c hR hfreq i j).trans
    (mul_le_mul_of_nonneg_right hbudget (sq_nonneg R))
  have h := (abs_iteratedDeriv_realFourierSum_line_le s
    (hessianFourierCoefficients c i j) v (Pi.single l 1) hR
    (fun ω hω ↦ hfreq ω hω l) k t).trans
      (mul_le_mul_of_nonneg_right hb (pow_nonneg hR k))
  convert h using 1
  · rfl
  · rw [pow_add]
    ring

theorem integratedHessianMatrix_sub_const (f : (Fin n → ℝ) → ℝ) (b : ℝ)
    (z v : Fin n → ℝ) :
    integratedHessianMatrix (fun y ↦ f y - b) z v = integratedHessianMatrix f z v := by
  have heq : fderiv ℝ (fun y ↦ f y - b) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const b
  simp only [integratedHessianMatrix, integratedHessianBilinear, heq]

theorem periodicCosineLift_sub_C (p : MvPolynomial (Fin n) ℝ) (b : ℝ) :
    periodicCosineLift (p - MvPolynomial.C b) = fun y ↦ periodicCosineLift p y - b := by
  funext y
  simp [periodicCosineLift]

/-- Uniform coordinate jets of the integrated Hessian, independent of the base point. -/
theorem integratedHessianMatrix_periodicCosineLift_coordinate_hasGevreyDerivBoundAt
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {η U : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (z v : Fin n → ℝ) (i j l : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt
      (fun a ↦ integratedHessianMatrix (periodicCosineLift p) z (v + a • Pi.single l 1) i j)
      t η (U * (2 * Real.pi * D) ^ 2) (2 * Real.pi * D) := by
  let p₀ := p - MvPolynomial.C (polyMin p)
  have hD₀ : p₀.totalDegree ≤ D := (totalDegree_sub_C_le p (polyMin p)).trans hD
  have heq : realFourierSum (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) =
      periodicCosineLift p₀ := funext (realFourierSum_cosineFourierPolynomial p₀)
  have hb : (∑ ω ∈ (cosineFourierPolynomial p₀).support,
      ‖cosineFourierPolynomial p₀ ω‖) ≤ U := by
    change (cosineFourierPolynomial p₀).l1Norm ≤ U
    rw [← cubeFourierNorm_eq_l1Norm]
    exact hbudget
  have h := integratedHessianMatrix_realFourierSum_coordinate_hasGevreyDerivBoundAt
    (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) z v hη hU
    (by positivity : 0 ≤ 2 * Real.pi * D) hb
    (fun ω hω i ↦ angularFrequency_coordinate_le_of_degree p₀ hD₀ ω hω i) i j l t
  rw [heq, show periodicCosineLift p₀ = fun y ↦ periodicCosineLift p y - polyMin p from
    periodicCosineLift_sub_C p (polyMin p)] at h
  simpa only [integratedHessianMatrix_sub_const] using h

theorem hessianMatrix_sub_const (f : (Fin n → ℝ) → ℝ) (b : ℝ) (y : Fin n → ℝ) :
    hessianMatrix (fun x ↦ f x - b) y = hessianMatrix f y := by
  have heq : fderiv ℝ (fun x ↦ f x - b) = fderiv ℝ f :=
    funext fun x ↦ fderiv_sub_const b
  simp only [hessianMatrix, heq]

theorem abs_hessianMatrix_periodicCosineLift_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U : ℝ} (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (y : Fin n → ℝ) (i j : Fin n) :
    |hessianMatrix (periodicCosineLift p) y i j| ≤ U * (2 * Real.pi * D) ^ 2 := by
  let p₀ := p - MvPolynomial.C (polyMin p)
  have hD₀ : p₀.totalDegree ≤ D := (totalDegree_sub_C_le p (polyMin p)).trans hD
  have heq : realFourierSum (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) =
      periodicCosineLift p₀ := funext (realFourierSum_cosineFourierPolynomial p₀)
  have hb : (∑ ω ∈ (cosineFourierPolynomial p₀).support,
      ‖cosineFourierPolynomial p₀ ω‖) ≤ U := by
    change (cosineFourierPolynomial p₀).l1Norm ≤ U
    rw [← cubeFourierNorm_eq_l1Norm]
    exact hbudget
  have h := abs_iteratedDeriv_hessianMatrix_realFourierSum_coordinate_le
    (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) y hU
    (by positivity : 0 ≤ 2 * Real.pi * D) hb
    (fun ω hω i ↦ angularFrequency_coordinate_le_of_degree p₀ hD₀ ω hω i) i j i 0 0
  rw [heq, show periodicCosineLift p₀ = fun y ↦ periodicCosineLift p y - polyMin p from
    periodicCosineLift_sub_C p (polyMin p)] at h
  simpa only [hessianMatrix_sub_const, iteratedDeriv_zero, zero_smul, add_zero, zero_add] using h

theorem abs_integratedHessianMatrix_periodicCosineLift_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U : ℝ} (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (z v : Fin n → ℝ) (i j : Fin n) :
    |integratedHessianMatrix (periodicCosineLift p) z v i j| ≤ U * (2 * Real.pi * D) ^ 2 := by
  have h := integratedHessianMatrix_periodicCosineLift_coordinate_hasGevreyDerivBoundAt
    p hD (le_refl 0) hU hbudget z v i j i 0
  simpa only [iteratedDeriv_zero, zero_smul, add_zero, pow_zero, gevreyWeight_zero, mul_one] using
    h.bound 0

/-- A one-frequency scalar profile for qualitative smoothness of weighted integrals. -/
def scalarFourierIntegralProfile (c : ℂ) (t : ℝ) : ℝ :=
  weightedFourierIntegral {(fun _ : Fin 1 ↦ (1 : ℤ))} (fun _ ↦ c) 0 (fun _ ↦ t)

theorem contDiff_scalarFourierIntegralProfile (c : ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (scalarFourierIntegralProfile c) := by
  have hf : ∀ ω ∈ ({(fun _ : Fin 1 ↦ (1 : ℤ))} : Finset (Fin 1 → ℤ)),
      |angularFrequency ω (fun _ ↦ (1 : ℝ))| ≤ 2 * Real.pi := by
    intro ω hω
    simp only [Finset.mem_singleton] at hω
    subst ω
    simp [angularFrequency, abs_of_pos Real.pi_pos]
  have h := contDiff_weightedFourierIntegral_line
    {(fun _ : Fin 1 ↦ (1 : ℤ))} (fun _ ↦ c) 0 0 (fun _ ↦ 1)
    (norm_nonneg c) (by positivity : 0 ≤ 2 * Real.pi) (by simp) hf
  change ContDiff ℝ (↑(⊤ : ℕ∞))
    (fun t ↦ weightedFourierIntegral {(fun _ : Fin 1 ↦ (1 : ℤ))}
      (fun _ ↦ c) 0 (fun _ ↦ t))
  simpa only [zero_add, Pi.smul_def, smul_eq_mul, mul_one] using h

theorem realFourierCharacter_add_smul (ω : Fin n → ℤ) (z v : Fin n → ℝ) (u : ℝ) :
    realFourierCharacter ω (z + u • v) = realFourierCharacter ω z *
      Complex.exp (((u * angularFrequency ω v : ℝ) : ℂ) * Complex.I) := by
  simp only [realFourierCharacter, angularFrequency_add_smul, Complex.ofReal_add,
    add_mul, Complex.exp_add]

theorem realFourierTerm_eq_scalar_profile_term (c : ℂ) (ω : Fin n → ℤ)
    (z v : Fin n → ℝ) (u : ℝ) :
    realFourierTerm c ω (z + u • v) =
      realFourierTerm (c * realFourierCharacter ω z) (fun _ : Fin 1 ↦ 1)
        (u • fun _ ↦ ∑ i, (ω i : ℝ) * v i) := by
  unfold realFourierTerm
  rw [realFourierCharacter_add_smul, mul_assoc]
  congr 2
  unfold realFourierCharacter angularFrequency
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, one_smul, one_mul,
    Pi.smul_apply, smul_eq_mul,
    Int.cast_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  ring_nf

theorem weightedFourierIntegral_eq_sum_profiles (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z v : Fin n → ℝ) :
    weightedFourierIntegral s c z v =
      ∑ ω ∈ s, scalarFourierIntegralProfile (c ω * realFourierCharacter ω z)
        (∑ i, (ω i : ℝ) * v i) := by
  unfold weightedFourierIntegral realFourierSum
  simp only [mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro ω hω
    unfold scalarFourierIntegralProfile weightedFourierIntegral realFourierSum
    simp only [sum_singleton, zero_add]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    exact congrArg (fun a ↦ (1 - u) * a)
      (realFourierTerm_eq_scalar_profile_term (c ω) ω z v u)
  · intro ω hω
    have hc : Continuous (fun u : ℝ ↦ (1 - u) * realFourierTerm (c ω) ω (z + u • v)) :=
      (continuous_const.sub continuous_id).mul
        ((contDiff_realFourierTerm (c ω) ω 0).continuous.comp (by fun_prop))
    exact hc.continuousOn.integrableOn_Icc

theorem contDiff_weightedFourierIntegral (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (z : Fin n → ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (weightedFourierIntegral s c z) := by
  have heq : weightedFourierIntegral s c z = fun v ↦
      ∑ ω ∈ s, scalarFourierIntegralProfile (c ω * realFourierCharacter ω z)
        (∑ i, (ω i : ℝ) * v i) := funext (weightedFourierIntegral_eq_sum_profiles s c z)
  rw [heq]
  apply ContDiff.sum
  intro ω hω
  apply (contDiff_scalarFourierIntegralProfile _).comp
  exact ContDiff.sum fun i hi ↦ contDiff_const.mul (by fun_prop)

theorem contDiff_integratedHessianMatrix_periodicCosineLift_entry
    (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) (i j : Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun v ↦ integratedHessianMatrix (periodicCosineLift p) z v i j) := by
  have heq : periodicCosineLift p =
      realFourierSum (cosineFourierPolynomial p).support (cosineFourierPolynomial p) :=
    (funext (realFourierSum_cosineFourierPolynomial p)).symm
  simp_rw [heq, integratedHessianMatrix_realFourierSum]
  exact contDiff_weightedFourierIntegral _ _ z

theorem abs_iteratedDeriv_hessianMatrix_periodicCosineLift_coordinate_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U : ℝ} (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (v : Fin n → ℝ) (i j l : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k
      (fun a ↦ hessianMatrix (periodicCosineLift p) (v + a • Pi.single l 1) i j) t| ≤
      U * (2 * Real.pi * D) ^ (k + 2) := by
  let p₀ := p - MvPolynomial.C (polyMin p)
  have hD₀ : p₀.totalDegree ≤ D := (totalDegree_sub_C_le p (polyMin p)).trans hD
  have heq : realFourierSum (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) =
      periodicCosineLift p₀ := funext (realFourierSum_cosineFourierPolynomial p₀)
  have hb : (∑ ω ∈ (cosineFourierPolynomial p₀).support,
      ‖cosineFourierPolynomial p₀ ω‖) ≤ U := by
    change (cosineFourierPolynomial p₀).l1Norm ≤ U
    rw [← cubeFourierNorm_eq_l1Norm]
    exact hbudget
  have h := abs_iteratedDeriv_hessianMatrix_realFourierSum_coordinate_le
    (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) v hU
    (by positivity : 0 ≤ 2 * Real.pi * D) hb
    (fun ω hω i ↦ angularFrequency_coordinate_le_of_degree p₀ hD₀ ω hω i) i j l k t
  rw [heq, show periodicCosineLift p₀ = fun y ↦ periodicCosineLift p y - polyMin p from
    periodicCosineLift_sub_C p (polyMin p)] at h
  simpa only [hessianMatrix_sub_const] using h

theorem abs_iteratedDeriv_integratedHessianMatrix_realFourierSum_coordinate_le
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (z v : Fin n → ℝ)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, ∀ i, |angularFrequency ω (Pi.single i 1)| ≤ R)
    (i j l : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k
      (fun a ↦ integratedHessianMatrix (realFourierSum s c) z
        (v + a • Pi.single l 1) i j) t| ≤
      U * R ^ (k + 2) := by
  simp_rw [integratedHessianMatrix_realFourierSum]
  have hb := (hessianFourierCoefficients_budget s c hR hfreq i j).trans
    (mul_le_mul_of_nonneg_right hbudget (sq_nonneg R))
  have h := abs_iteratedDeriv_weightedFourierIntegral_line_le s
    (hessianFourierCoefficients c i j) z v (Pi.single l 1)
    (mul_nonneg hU (sq_nonneg R)) hR hb (fun ω hω ↦ hfreq ω hω l) k t
  apply h.trans_eq
  rw [pow_add]
  ring

theorem abs_iteratedDeriv_integratedHessianMatrix_periodicCosineLift_coordinate_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {U : ℝ} (hU : 0 ≤ U) (hbudget : centeredCubeFourierNorm p ≤ U)
    (z v : Fin n → ℝ) (i j l : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k
      (fun a ↦ integratedHessianMatrix (periodicCosineLift p) z
        (v + a • Pi.single l 1) i j) t| ≤
      U * (2 * Real.pi * D) ^ (k + 2) := by
  let p₀ := p - MvPolynomial.C (polyMin p)
  have hD₀ : p₀.totalDegree ≤ D := (totalDegree_sub_C_le p (polyMin p)).trans hD
  have heq : realFourierSum (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) =
      periodicCosineLift p₀ := funext (realFourierSum_cosineFourierPolynomial p₀)
  have hb : (∑ ω ∈ (cosineFourierPolynomial p₀).support,
      ‖cosineFourierPolynomial p₀ ω‖) ≤ U := by
    change (cosineFourierPolynomial p₀).l1Norm ≤ U
    rw [← cubeFourierNorm_eq_l1Norm]
    exact hbudget
  have h := abs_iteratedDeriv_integratedHessianMatrix_realFourierSum_coordinate_le
    (cosineFourierPolynomial p₀).support (cosineFourierPolynomial p₀) z v hU
    (by positivity : 0 ≤ 2 * Real.pi * D) hb
    (fun ω hω i ↦ angularFrequency_coordinate_le_of_degree p₀ hD₀ ω hω i) i j l k t
  rw [heq, show periodicCosineLift p₀ = fun y ↦ periodicCosineLift p y - polyMin p from
    periodicCosineLift_sub_C p (polyMin p)] at h
  simpa only [integratedHessianMatrix_sub_const] using h

end OptimalConvergenceRates.StretchedExponentialConvergence
