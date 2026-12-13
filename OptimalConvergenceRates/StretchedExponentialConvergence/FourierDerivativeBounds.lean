import OptimalConvergenceRates.StretchedExponentialConvergence.FourierNorm
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyScalar
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Derivative bounds from finite Fourier coefficients

Period-one characters on real coordinate space give exact scalar line derivatives.
Their derivative bounds use the Fourier coefficient budget and the frequency radius.
-/

open Finset
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

/-- Angular frequency of a character along a real direction. -/
def angularFrequency (ω : Fin n → ℤ) (v : Fin n → ℝ) : ℝ :=
  2 * Real.pi * ∑ i, (ω i : ℝ) * v i

/-- A period-one Fourier character lifted to real coordinate space. -/
def realFourierCharacter (ω : Fin n → ℤ) (y : Fin n → ℝ) : ℂ :=
  Complex.exp ((angularFrequency ω y : ℂ) * Complex.I)

theorem angularFrequency_add_smul (ω : Fin n → ℤ) (y v : Fin n → ℝ) (t : ℝ) :
    angularFrequency ω (y + t • v) = angularFrequency ω y + t * angularFrequency ω v := by
  simp only [angularFrequency, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    sum_add_distrib]
  rw [show (∑ i, (ω i : ℝ) * (t * v i)) = t * ∑ i, (ω i : ℝ) * v i by
    rw [mul_sum]; apply sum_congr rfl; intro i hi; ring]
  ring

@[simp] theorem angularFrequency_single (ω : Fin n → ℤ) (j : Fin n) :
    angularFrequency ω (Pi.single j 1) = 2 * Real.pi * ω j := by
  simp [angularFrequency, Pi.single_apply]

@[simp] theorem norm_realFourierCharacter (ω : Fin n → ℤ) (y : Fin n → ℝ) :
    ‖realFourierCharacter ω y‖ = 1 := by
  simp [realFourierCharacter, Complex.norm_exp]

theorem realFourierCharacter_eq_mFourier (ω : Fin n → ℤ) (y : Fin n → ℝ) :
    realFourierCharacter ω y = UnitAddTorus.mFourier ω (fun i ↦ (y i : UnitAddCircle)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  simp only [realFourierCharacter, angularFrequency, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast, mul_sum, sum_mul,
    Complex.ofReal_one, div_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  ring

theorem contDiff_realFourierCharacter (ω : Fin n → ℤ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (realFourierCharacter ω) := by
  unfold realFourierCharacter
  have hr : ContDiff ℝ k (angularFrequency ω) := by
    unfold angularFrequency
    exact contDiff_const.mul (ContDiff.sum fun i hi ↦
      contDiff_const.mul (by fun_prop))
  have h : ContDiff ℝ k (fun y ↦ (angularFrequency ω y : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp hr
  exact (h.mul contDiff_const).cexp

/-- A real Fourier term, including its possibly complex coefficient. -/
def realFourierTerm (c : ℂ) (ω : Fin n → ℤ) (y : Fin n → ℝ) : ℝ :=
  (c * realFourierCharacter ω y).re

theorem contDiff_realFourierTerm (c : ℂ) (ω : Fin n → ℤ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (realFourierTerm c ω) := by
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_realFourierCharacter ω k))

theorem hasDerivAt_realFourierTerm_line (c : ℂ) (ω : Fin n → ℤ)
    (y v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ realFourierTerm c ω (y + s • v))
      (realFourierTerm (c * ((angularFrequency ω v : ℂ) * Complex.I)) ω (y + t • v)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul
    ((angularFrequency ω v : ℂ) * Complex.I)).const_add
      ((angularFrequency ω y : ℂ) * Complex.I)).cexp.const_mul c
  have hr := h.real_of_complex
  convert hr using 1
  · funext s
    simp only [realFourierTerm, realFourierCharacter, angularFrequency_add_smul,
      Complex.ofReal_add, Complex.ofReal_mul, id_eq]
    congr 2
    ring_nf
  · simp only [realFourierTerm, realFourierCharacter, angularFrequency_add_smul,
      Complex.ofReal_add, Complex.ofReal_mul, id_eq, mul_one]
    congr 1
    ring_nf

theorem iteratedDeriv_realFourierTerm_line (c : ℂ) (ω : Fin n → ℤ)
    (y v : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ realFourierTerm c ω (y + s • v)) t =
      realFourierTerm (c * ((angularFrequency ω v : ℂ) * Complex.I) ^ k) ω
        (y + t • v) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun s ↦ realFourierTerm c ω (y + s • v)) =
          fun s ↦ realFourierTerm (c * ((angularFrequency ω v : ℂ) * Complex.I)) ω
            (y + s • v) := funext fun s ↦ (hasDerivAt_realFourierTerm_line c ω y v s).deriv
      rw [hd, ih]
      congr 1
      ring

theorem abs_iteratedDeriv_realFourierTerm_line_le (c : ℂ) (ω : Fin n → ℤ)
    (y v : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun s ↦ realFourierTerm c ω (y + s • v)) t| ≤
      ‖c‖ * |angularFrequency ω v| ^ k := by
  rw [iteratedDeriv_realFourierTerm_line, realFourierTerm]
  calc
    _ ≤ ‖c * ((angularFrequency ω v : ℂ) * Complex.I) ^ k *
        realFourierCharacter ω (y + t • v)‖ := Complex.abs_re_le_norm _
    _ = _ := by simp [norm_pow]

/-- A real finite Fourier sum with a fixed frequency set. -/
def realFourierSum (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (y : Fin n → ℝ) : ℝ := ∑ ω ∈ s, realFourierTerm (c ω) ω y

theorem contDiff_realFourierSum (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (k : WithTop ℕ∞) : ContDiff ℝ k (realFourierSum s c) := by
  exact ContDiff.sum fun ω hω ↦ contDiff_realFourierTerm (c ω) ω k

theorem hasDerivAt_realFourierSum_line (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (y v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun a ↦ realFourierSum s c (y + a • v))
      (realFourierSum s (fun ω ↦ c ω * ((angularFrequency ω v : ℂ) * Complex.I))
        (y + t • v)) t := by
  simpa only [realFourierSum, sum_fn] using
    HasDerivAt.sum (u := s) (fun ω hω ↦ hasDerivAt_realFourierTerm_line (c ω) ω y v t)

theorem iteratedDeriv_realFourierSum_line (s : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (y v : Fin n → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun a ↦ realFourierSum s c (y + a • v)) t =
      realFourierSum s (fun ω ↦ c ω * ((angularFrequency ω v : ℂ) * Complex.I) ^ k)
        (y + t • v) := by
  unfold realFourierSum
  rw [iteratedDeriv_fun_sum]
  · exact sum_congr rfl fun ω hω ↦ iteratedDeriv_realFourierTerm_line (c ω) ω y v k t
  · intro ω hω
    exact ((contDiff_realFourierTerm (c ω) ω k).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt

theorem abs_iteratedDeriv_realFourierSum_line_le
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (y v : Fin n → ℝ)
    {R : ℝ} (_hR : 0 ≤ R) (hfreq : ∀ ω ∈ s, |angularFrequency ω v| ≤ R)
    (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun a ↦ realFourierSum s c (y + a • v)) t| ≤
      (∑ ω ∈ s, ‖c ω‖) * R ^ k := by
  rw [iteratedDeriv_realFourierSum_line, realFourierSum]
  calc
    _ ≤ ∑ ω ∈ s, |realFourierTerm
        (c ω * ((angularFrequency ω v : ℂ) * Complex.I) ^ k) ω (y + t • v)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω ∈ s, ‖c ω‖ * R ^ k := by
      apply sum_le_sum
      intro ω hω
      rw [← iteratedDeriv_realFourierTerm_line]
      exact (abs_iteratedDeriv_realFourierTerm_line_le (c ω) ω y v k t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfreq ω hω) k)
          (norm_nonneg _))
    _ = _ := (sum_mul s (fun ω ↦ ‖c ω‖) (R ^ k)).symm

theorem one_le_gevreyWeight {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    1 ≤ gevreyWeight η k := by
  have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  exact one_le_mul_of_one_le_of_one_le hfac (Real.one_le_rpow hfac hη)

theorem realFourierSum_line_hasGevreyDerivBoundAt
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (y v : Fin n → ℝ)
    {η U R : ℝ} (hη : 0 ≤ η) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hbudget : (∑ ω ∈ s, ‖c ω‖) ≤ U)
    (hfreq : ∀ ω ∈ s, |angularFrequency ω v| ≤ R) (t : ℝ) :
    HasGevreyDerivBoundAt (fun a ↦ realFourierSum s c (y + a • v)) t η U R := by
  refine ⟨((contDiff_realFourierSum s c (↑(⊤ : ℕ∞))).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt, fun k ↦ ?_⟩
  calc
    _ ≤ (∑ ω ∈ s, ‖c ω‖) * R ^ k :=
      abs_iteratedDeriv_realFourierSum_line_le s c y v hR hfreq k t
    _ ≤ U * R ^ k := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hR k)
    _ ≤ U * R ^ k * gevreyWeight η k :=
      le_mul_of_one_le_right (mul_nonneg hU (pow_nonneg hR k)) (one_le_gevreyWeight hη k)

theorem realFourierSum_support_eq_eval (q : FiniteFourierPolynomial n) (y : Fin n → ℝ) :
    realFourierSum q.support q y =
      (q.eval (fun i ↦ (y i : UnitAddCircle))).re := by
  simp only [realFourierSum, realFourierTerm, realFourierCharacter_eq_mFourier,
    FiniteFourierPolynomial.eval, Finsupp.sum, Complex.re_sum]

theorem realFourierSum_cosineFourierPolynomial (p : MvPolynomial (Fin n) ℝ)
    (y : Fin n → ℝ) :
    realFourierSum (cosineFourierPolynomial p).support (cosineFourierPolynomial p) y =
      periodicCosineLift p y := by
  rw [realFourierSum_support_eq_eval, eval_cosineFourierPolynomial]
  simp [complexCosineLift, cosineLift_coe]

theorem angularFrequency_coordinate_le_of_degree (p : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hD : p.totalDegree ≤ D) (ω : Fin n → ℤ)
    (hω : ω ∈ (cosineFourierPolynomial p).support) (j : Fin n) :
    |angularFrequency ω (Pi.single j 1)| ≤ 2 * Real.pi * D := by
  rw [angularFrequency_single, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (abs_frequency_le_totalDegree p ω (Finsupp.mem_support_iff.mp hω) j).trans
    (Int.ofNat_le.mpr hD)
  exact_mod_cast h

/-- All coordinate derivatives are controlled by the Fourier budget and the polynomial degree. -/
theorem abs_iteratedDeriv_periodicCosineLift_coordinate_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    (y : Fin n → ℝ) (j : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun a ↦ periodicCosineLift p (y + a • Pi.single j 1)) t| ≤
      cubeFourierNorm p * (2 * Real.pi * D) ^ k := by
  have heq : periodicCosineLift p =
      realFourierSum (cosineFourierPolynomial p).support (cosineFourierPolynomial p) :=
    funext fun y ↦ (realFourierSum_cosineFourierPolynomial p y).symm
  rw [heq, cubeFourierNorm_eq_l1Norm]
  exact abs_iteratedDeriv_realFourierSum_line_le _ _ y _ (by positivity)
    (fun ω hω ↦ angularFrequency_coordinate_le_of_degree p hD ω hω j) k t

theorem totalDegree_sub_C_le (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    (p - MvPolynomial.C c).totalDegree ≤ p.totalDegree := by
  have heq : p - MvPolynomial.C c = p + MvPolynomial.C (-c) := by rw [map_neg, sub_eq_add_neg]
  rw [heq]
  exact (MvPolynomial.totalDegree_add p (MvPolynomial.C (-c))).trans (by simp)

/-- The centered cosine lift has derivative amplitude exactly its centered Fourier budget. -/
theorem abs_iteratedDeriv_centeredPeriodicCosineLift_coordinate_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    (y : Fin n → ℝ) (j : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun a ↦ periodicCosineLift p (y + a • Pi.single j 1) - polyMin p) t| ≤
      centeredCubeFourierNorm p * (2 * Real.pi * D) ^ k := by
  simpa [periodicCosineLift, centeredCubeFourierNorm] using
    abs_iteratedDeriv_periodicCosineLift_coordinate_le (p - MvPolynomial.C (polyMin p))
      ((totalDegree_sub_C_le p (polyMin p)).trans hD) y j k t

/-- Updating one coordinate is a coordinate line with its base coordinate set to zero. -/
theorem update_eq_zero_add_single (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    Function.update y j t = Function.update y j 0 + t • Pi.single j 1 := by
  classical
  ext i
  by_cases hi : i = j <;> subst_vars <;> simp_all

theorem abs_iteratedDeriv_centeredPeriodicCosineLift_update_le
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    (y : Fin n → ℝ) (j : Fin n) (k : ℕ) (t : ℝ) :
    |iteratedDeriv k (fun a ↦ periodicCosineLift p (Function.update y j a) - polyMin p) t| ≤
      centeredCubeFourierNorm p * (2 * Real.pi * D) ^ k := by
  have heq : (fun a ↦ periodicCosineLift p (Function.update y j a) - polyMin p) =
      fun a ↦ periodicCosineLift p (Function.update y j 0 + a • Pi.single j 1) - polyMin p :=
    funext fun a ↦ congrArg (fun v ↦ periodicCosineLift p v - polyMin p)
      (update_eq_zero_add_single y j a)
  rw [heq]
  exact abs_iteratedDeriv_centeredPeriodicCosineLift_coordinate_le p hD _ j k t

theorem centeredPeriodicCosineLift_coordinate_hasGevreyDerivBoundAt
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {η : ℝ} (hη : 0 ≤ η) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt
      (fun a ↦ periodicCosineLift p (y + a • Pi.single j 1) - polyMin p) t η
      (centeredCubeFourierNorm p) (2 * Real.pi * D) := by
  refine ⟨(((contDiff_periodicCosineLift p (↑(⊤ : ℕ∞))).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))).sub contDiff_const).contDiffAt,
    fun k ↦ ?_⟩
  apply (abs_iteratedDeriv_centeredPeriodicCosineLift_coordinate_le p hD y j k t).trans
  exact le_mul_of_one_le_right
    (mul_nonneg (fourierL1Norm_nonneg _) (by positivity)) (one_le_gevreyWeight hη k)

theorem centeredPeriodicCosineLift_update_hasGevreyDerivBoundAt
    (p : MvPolynomial (Fin n) ℝ) {D : ℕ} (hD : p.totalDegree ≤ D)
    {η : ℝ} (hη : 0 ≤ η) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    HasGevreyDerivBoundAt
      (fun a ↦ periodicCosineLift p (Function.update y j a) - polyMin p) t η
      (centeredCubeFourierNorm p) (2 * Real.pi * D) := by
  apply (centeredPeriodicCosineLift_coordinate_hasGevreyDerivBoundAt p hD hη
    (Function.update y j 0) j t).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun a ↦ congrArg
    (fun v ↦ periodicCosineLift p v - polyMin p) (update_eq_zero_add_single y j a)

end OptimalConvergenceRates.StretchedExponentialConvergence
