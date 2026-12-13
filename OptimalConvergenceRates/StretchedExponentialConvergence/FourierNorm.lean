import OptimalConvergenceRates.StretchedExponentialConvergence.CosineLift
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Int.Interval

/-!
# Fourier norms with the period-one normalization

The Fourier norm is defined from the integral Fourier coefficients. Generic inequalities
use summability hypotheses; finite Fourier polynomials supply these hypotheses constructively.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {n : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The Fourier ℓ¹ expression, used as a norm only after proving summability. -/
def fourierL1Norm (f : UnitAddTorus (Fin n) → ℂ) : ℝ :=
  ∑' ω, ‖mFourierCoeff f ω‖

/-- The complexification of the real-valued cosine lift. -/
def complexCosineLift (p : MvPolynomial (Fin n) ℝ) (y : UnitAddTorus (Fin n)) : ℂ :=
  cosineLift p y

/-- The Fourier norm of the uncentered polynomial's cosine lift. -/
def cubeFourierNorm (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  fourierL1Norm (complexCosineLift p)

/-- The Fourier norm after centering at the cube minimum. -/
def centeredCubeFourierNorm (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  cubeFourierNorm (p - MvPolynomial.C (polyMin p))

/-- A finitely supported frequency expansion on the unit torus. -/
abbrev FiniteFourierPolynomial (n : ℕ) := (Fin n → ℤ) →₀ ℂ

theorem mFourierCoeff_mFourier (a b : Fin n → ℤ) :
    mFourierCoeff (mFourier b) a = if a = b then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin n))) a b
  simpa only [ContinuousMap.inner_toLp, RCLike.inner_apply, ← mFourier_neg,
    mFourierCoeff, smul_eq_mul, mul_comm] using h

theorem mFourierCoeff_const_mul (f : UnitAddTorus (Fin n) → ℂ) (c : ℂ) (ω : Fin n → ℤ) :
    mFourierCoeff (fun y ↦ c * f y) ω = c * mFourierCoeff f ω := by
  simp only [mFourierCoeff, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem mFourierCoeff_add {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Continuous f) (hg : Continuous g) (ω : Fin n → ℤ) :
    mFourierCoeff (fun y ↦ f y + g y) ω = mFourierCoeff f ω + mFourierCoeff g ω := by
  simp only [mFourierCoeff, smul_add]
  apply integral_add
  · exact ((mFourier (-ω)).continuous.smul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((mFourier (-ω)).continuous.smul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

namespace FiniteFourierPolynomial

/-- Evaluation in the Fourier characters `exp (2 * π * I * ω · y)`. -/
def eval (q : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) : ℂ :=
  q.sum (fun ω c ↦ c * mFourier ω y)

/-- The finite sum of absolute coefficient values. -/
def l1Norm (q : FiniteFourierPolynomial n) : ℝ :=
  q.sum (fun _ c ↦ ‖c‖)

@[simp] theorem eval_zero (y : UnitAddTorus (Fin n)) : eval 0 y = 0 := by
  simp [eval]

@[simp] theorem eval_single (ω : Fin n → ℤ) (c : ℂ) (y : UnitAddTorus (Fin n)) :
    eval (Finsupp.single ω c) y = c * mFourier ω y := by
  simp [eval]

@[simp] theorem eval_add (q r : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    eval (q + r) y = eval q y + eval r y := by
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem continuous_eval (q : FiniteFourierPolynomial n) : Continuous (eval q) := by
  unfold eval Finsupp.sum
  fun_prop

/-- Finite coefficients agree with the integral Fourier coefficients, with no cutoff choices. -/
theorem mFourierCoeff_eval (q : FiniteFourierPolynomial n) (ω : Fin n → ℤ) :
    mFourierCoeff (eval q) ω = q ω := by
  classical
  induction q using Finsupp.induction with
  | zero => simp [eval, mFourierCoeff]
  | @single_add a c q ha hc ih =>
      change mFourierCoeff (fun y ↦ eval (Finsupp.single a c + q) y) ω = _
      simp only [eval_add, eval_single]
      rw [mFourierCoeff_add (by fun_prop) (continuous_eval q)]
      rw [mFourierCoeff_const_mul, mFourierCoeff_mFourier, ih]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
      by_cases h : ω = a <;> simp [h, eq_comm]

theorem summable_coeff_eval (q : FiniteFourierPolynomial n) :
    Summable (mFourierCoeff (eval q)) := by
  refine summable_of_ne_finset_zero (s := q.support) ?_
  intro ω hω
  rw [mFourierCoeff_eval]
  exact Finsupp.notMem_support_iff.mp hω

theorem summable_norm_coeff_eval (q : FiniteFourierPolynomial n) :
    Summable (fun ω ↦ ‖mFourierCoeff (eval q) ω‖) :=
  (summable_coeff_eval q).norm

theorem fourierL1Norm_eval (q : FiniteFourierPolynomial n) :
    fourierL1Norm (eval q) = l1Norm q := by
  unfold fourierL1Norm l1Norm Finsupp.sum
  simp only [mFourierCoeff_eval]
  exact tsum_eq_sum (fun ω hω ↦ by rw [Finsupp.notMem_support_iff.mp hω, norm_zero])

theorem l1Norm_eq_tsum (q : FiniteFourierPolynomial n) : l1Norm q = ∑' ω, ‖q ω‖ := by
  symm
  exact tsum_eq_sum (fun ω hω ↦ by rw [Finsupp.notMem_support_iff.mp hω, norm_zero])

theorem summable_norm (q : FiniteFourierPolynomial n) : Summable (fun ω ↦ ‖q ω‖) := by
  refine summable_of_ne_finset_zero (s := q.support) ?_
  intro ω hω
  rw [Finsupp.notMem_support_iff.mp hω, norm_zero]

@[simp] theorem l1Norm_single (ω : Fin n → ℤ) (c : ℂ) :
    l1Norm (Finsupp.single ω c) = ‖c‖ := by simp [l1Norm]

theorem l1Norm_sub_le (q r : FiniteFourierPolynomial n) :
    l1Norm (q - r) ≤ l1Norm q + l1Norm r := by
  simp only [l1Norm_eq_tsum]
  rw [← (summable_norm q).tsum_add (summable_norm r)]
  exact Summable.tsum_le_tsum (fun ω ↦ norm_sub_le (q ω) (r ω))
    (summable_norm (q - r)) ((summable_norm q).add (summable_norm r))

theorem norm_eval_le_l1Norm (q : FiniteFourierPolynomial n)
    (y : UnitAddTorus (Fin n)) : ‖eval q y‖ ≤ l1Norm q := by
  unfold eval l1Norm Finsupp.sum
  calc ‖∑ ω ∈ q.support, q ω * mFourier ω y‖
      ≤ ∑ ω ∈ q.support, ‖q ω * mFourier ω y‖ := norm_sum_le _ _
    _ = ∑ ω ∈ q.support, ‖q ω‖ := by
      apply Finset.sum_congr rfl
      intro ω hω
      simp [mFourier, norm_prod]

/-- Parseval's identity specialized to a finite Fourier expansion. -/
theorem sum_norm_sq_eq_integral (q : FiniteFourierPolynomial n) :
    q.sum (fun _ c ↦ ‖c‖ ^ 2) = ∫ y, ‖eval q y‖ ^ 2 := by
  let f : C(UnitAddTorus (Fin n), ℂ) := ⟨eval q, continuous_eval q⟩
  have h := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  have hcoeff : mFourierCoeff f = q := funext (mFourierCoeff_eval q)
  rw [hcoeff] at h
  have hsum : (∑' ω, ‖q ω‖ ^ 2) = q.sum (fun _ c ↦ ‖c‖ ^ 2) := by
    exact tsum_eq_sum (fun ω hω ↦ by rw [Finsupp.notMem_support_iff.mp hω, norm_zero]; simp)
  rw [← hsum, h.tsum_eq]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp volume (p := 2) (𝕜 := ℂ)] with y hy
  rw [hy]
  rfl

theorem l1Norm_le_sqrt_card_mul_bound (q : FiniteFourierPolynomial n) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ y, ‖eval q y‖ ≤ M) :
    l1Norm q ≤ Real.sqrt (q.support.card : ℝ) * M := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt q.support
    (fun _ ↦ (1 : ℝ)) (fun ω ↦ ‖q ω‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : q.sum (fun _ c ↦ ‖c‖ ^ 2) ≤ M ^ 2 := by
    rw [sum_norm_sq_eq_integral]
    calc
      (∫ y, ‖eval q y‖ ^ 2) ≤ ∫ _ : UnitAddTorus (Fin n), M ^ 2 := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)
        · exact integrable_const _
        · exact Filter.Eventually.of_forall
            (fun y ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound y) 2)
      _ = M ^ 2 := by simp
  exact hcs.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hM)) (Real.sqrt_nonneg _))

end FiniteFourierPolynomial

/-- The group-algebra realization makes multiplication of Fourier polynomials convolution. -/
private def fourierEvaluation (y : UnitAddTorus (Fin n)) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ)
    { toFun := fun ω ↦ mFourier ω.toAdd y
      map_one' := by simp [mFourier_zero]
      map_mul' := fun a b ↦ mFourier_add }

private theorem fourierEvaluation_eq_eval (q : AddMonoidAlgebra ℂ (Fin n → ℤ))
    (y : UnitAddTorus (Fin n)) :
    fourierEvaluation y q = FiniteFourierPolynomial.eval q.coeff y := by
  simp only [fourierEvaluation, AddMonoidAlgebra.lift_apply', Algebra.algebraMap_self,
    RingHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    FiniteFourierPolynomial.eval]

/-- The two frequencies of one cosine coordinate. -/
def cosineFrequency (i : Fin n) : AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  AddMonoidAlgebra.single (Pi.single i 1) (1 / 2) +
    AddMonoidAlgebra.single (-Pi.single i 1) (1 / 2)

private theorem fourierEvaluation_cosineFrequency (i : Fin n)
    (y : UnitAddTorus (Fin n)) :
    fourierEvaluation y (cosineFrequency i) = (torusCosineMap y i : ℂ) := by
  simp only [cosineFrequency, map_add, fourierEvaluation, AddMonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, smul_eq_mul,
    mFourier_neg, mFourier_single, torusCosineMap]
  apply Complex.ext <;> simp
  ring

/-- The exact finite Fourier expansion obtained by substituting the two cosine frequencies. -/
def cosineFourierPolynomial (p : MvPolynomial (Fin n) ℝ) : FiniteFourierPolynomial n :=
  (MvPolynomial.aeval cosineFrequency p).coeff

theorem eval_cosineFourierPolynomial (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) :
    FiniteFourierPolynomial.eval (cosineFourierPolynomial p) y = complexCosineLift p y := by
  unfold cosineFourierPolynomial
  rw [← fourierEvaluation_eq_eval]
  induction p using MvPolynomial.induction_on with
  | C c => simp [complexCosineLift, cosineLift, fourierEvaluation, mFourier_zero]
  | add p q hp hq => simpa [complexCosineLift, cosineLift] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
      simpa only [map_mul, MvPolynomial.aeval_X, fourierEvaluation_cosineFrequency,
        complexCosineLift, cosineLift, MvPolynomial.eval_X, Complex.ofReal_mul] using
        congrArg₂ (· * ·) hp (fourierEvaluation_cosineFrequency i y)

theorem mFourierCoeff_complexCosineLift (p : MvPolynomial (Fin n) ℝ) (ω : Fin n → ℤ) :
    mFourierCoeff (complexCosineLift p) ω = cosineFourierPolynomial p ω := by
  rw [← show FiniteFourierPolynomial.eval (cosineFourierPolynomial p) = complexCosineLift p
    from funext (eval_cosineFourierPolynomial p)]
  exact FiniteFourierPolynomial.mFourierCoeff_eval _ _

theorem summable_coeff_complexCosineLift (p : MvPolynomial (Fin n) ℝ) :
    Summable (mFourierCoeff (complexCosineLift p)) := by
  rw [← show FiniteFourierPolynomial.eval (cosineFourierPolynomial p) = complexCosineLift p
    from funext (eval_cosineFourierPolynomial p)]
  exact FiniteFourierPolynomial.summable_coeff_eval _

theorem cubeFourierNorm_eq_l1Norm (p : MvPolynomial (Fin n) ℝ) :
    cubeFourierNorm p = FiniteFourierPolynomial.l1Norm (cosineFourierPolynomial p) := by
  unfold cubeFourierNorm
  rw [← show FiniteFourierPolynomial.eval (cosineFourierPolynomial p) = complexCosineLift p
    from funext (eval_cosineFourierPolynomial p)]
  exact FiniteFourierPolynomial.fourierL1Norm_eval _

@[simp] theorem cosineFourierPolynomial_sub_C (p : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    cosineFourierPolynomial (p - MvPolynomial.C c) =
      cosineFourierPolynomial p - Finsupp.single 0 (c : ℂ) := by
  simp [cosineFourierPolynomial]

theorem norm_complexCosineLift_le_cubeFourierNorm (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : ‖complexCosineLift p y‖ ≤ cubeFourierNorm p := by
  rw [cubeFourierNorm_eq_l1Norm, ← eval_cosineFourierPolynomial]
  exact FiniteFourierPolynomial.norm_eval_le_l1Norm _ _

theorem abs_polyMin_le_cubeFourierNorm (p : MvPolynomial (Fin n) ℝ) :
    |polyMin p| ≤ cubeFourierNorm p := by
  obtain ⟨y, hy⟩ := exists_cosineLift_eq_polyMin p
  simpa only [complexCosineLift, Complex.norm_real, Real.norm_eq_abs, hy] using
    norm_complexCosineLift_le_cubeFourierNorm p y

/-- Centering incurs a factor of at most two, measured in the uncentered Fourier norm. -/
theorem centeredCubeFourierNorm_le_two_mul (p : MvPolynomial (Fin n) ℝ) :
    centeredCubeFourierNorm p ≤ 2 * cubeFourierNorm p := by
  unfold centeredCubeFourierNorm
  rw [cubeFourierNorm_eq_l1Norm, cosineFourierPolynomial_sub_C]
  calc FiniteFourierPolynomial.l1Norm
        (cosineFourierPolynomial p - Finsupp.single 0 (polyMin p : ℂ))
      ≤ FiniteFourierPolynomial.l1Norm (cosineFourierPolynomial p) + |polyMin p| := by
        simpa only [FiniteFourierPolynomial.l1Norm_single, Complex.norm_real,
          Real.norm_eq_abs] using FiniteFourierPolynomial.l1Norm_sub_le
          (cosineFourierPolynomial p) (Finsupp.single 0 (polyMin p : ℂ))
    _ ≤ 2 * cubeFourierNorm p := by
      rw [← cubeFourierNorm_eq_l1Norm]
      linarith [abs_polyMin_le_cubeFourierNorm p]

/-- The ℓ¹ frequency radius, as a natural number. -/
def frequencyWeight (ω : Fin n → ℤ) : ℕ := ∑ i, (ω i).natAbs

@[simp] theorem frequencyWeight_zero : frequencyWeight (0 : Fin n → ℤ) = 0 := by
  simp [frequencyWeight]

theorem frequencyWeight_add_le (a b : Fin n → ℤ) :
    frequencyWeight (a + b) ≤ frequencyWeight a + frequencyWeight b := by
  simp only [frequencyWeight, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ Int.natAbs_add_le _ _)

@[simp] theorem frequencyWeight_single (i : Fin n) :
    frequencyWeight (Pi.single i 1) = 1 := by
  classical
  simp [frequencyWeight, Pi.single_apply, apply_ite]

@[simp] theorem frequencyWeight_neg (ω : Fin n → ℤ) :
    frequencyWeight (-ω) = frequencyWeight ω := by
  simp [frequencyWeight]

private theorem frequencyDegree_cosineFrequency (i : Fin n) :
    (cosineFrequency i).coeff.support.sup frequencyWeight ≤ 1 := by
  classical
  apply (AddMonoidAlgebra.sup_support_coeff_add_le frequencyWeight _ _).trans
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.support_single _
    (by norm_num : (1 / 2 : ℂ) ≠ 0), Finset.sup_singleton,
    frequencyWeight_single, frequencyWeight_neg, sup_idem, le_refl]

private theorem frequencyDegree_constant (c : ℝ) :
    (algebraMap ℝ (AddMonoidAlgebra ℂ (Fin n → ℤ)) c).coeff.support.sup
      frequencyWeight = 0 := by
  classical
  change (Finsupp.single (0 : Fin n → ℤ) (c : ℂ)).support.sup frequencyWeight = 0
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro ω hω
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hω)]
  simp

private theorem frequencyDegree_monomial (d : Fin n →₀ ℕ) (c : ℝ) :
    (MvPolynomial.aeval cosineFrequency (MvPolynomial.monomial d c)).coeff.support.sup
      frequencyWeight ≤ d.sum (fun _ k ↦ k) := by
  classical
  rw [MvPolynomial.aeval_monomial]
  refine (AddMonoidAlgebra.sup_support_coeff_mul_le frequencyWeight_add_le _ _).trans ?_
  rw [frequencyDegree_constant, zero_add]
  refine (AddMonoidAlgebra.sup_support_coeff_finsetProd_le
    (by simp : frequencyWeight (0 : Fin n → ℤ) ≤ 0) frequencyWeight_add_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact (AddMonoidAlgebra.sup_support_pow_le (by simp) frequencyWeight_add_le _ _).trans
    (by simpa using
      Nat.mul_le_mul_left (d i) (frequencyDegree_cosineFrequency i))

private theorem frequencyDegree_sum {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (D : ℕ)
    (h : ∀ i ∈ s, (f i).coeff.support.sup frequencyWeight ≤ D) :
    (∑ i ∈ s, f i).coeff.support.sup frequencyWeight ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (AddMonoidAlgebra.sup_support_coeff_add_le _ _ _).trans
        (sup_le (h i (Finset.mem_insert_self _ _))
          (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))))

/-- Every nonzero Fourier coefficient has ℓ¹ frequency at most the polynomial's total degree. -/
theorem frequencyWeight_le_totalDegree (p : MvPolynomial (Fin n) ℝ)
    (ω : Fin n → ℤ) (hω : cosineFourierPolynomial p ω ≠ 0) :
    frequencyWeight ω ≤ p.totalDegree := by
  classical
  apply (Finset.le_sup (f := frequencyWeight) (Finsupp.mem_support_iff.mpr hω)).trans
  change (MvPolynomial.aeval cosineFrequency p).coeff.support.sup frequencyWeight ≤ _
  conv_lhs => rw [p.as_sum, map_sum]
  apply frequencyDegree_sum
  intro d hd
  exact (frequencyDegree_monomial d (p.coeff d)).trans (MvPolynomial.le_totalDegree hd)

theorem abs_frequency_le_totalDegree (p : MvPolynomial (Fin n) ℝ)
    (ω : Fin n → ℤ) (hω : cosineFourierPolynomial p ω ≠ 0) (i : Fin n) :
    |ω i| ≤ (p.totalDegree : ℤ) := by
  have hi : (ω i).natAbs ≤ frequencyWeight ω :=
    Finset.single_le_sum (f := fun j ↦ (ω j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hi.trans (frequencyWeight_le_totalDegree p ω hω)

/-- The signed frequency box used for Fourier truncation. -/
def frequencyBox (n D : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ ↦ Finset.Icc (-(D : ℤ)) (D : ℤ))

@[simp] theorem mem_frequencyBox (D : ℕ) (ω : Fin n → ℤ) :
    ω ∈ frequencyBox n D ↔ ∀ i, |ω i| ≤ (D : ℤ) := by
  simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem card_frequencyBox (n D : ℕ) :
    (frequencyBox n D).card = (2 * D + 1) ^ n := by
  simp only [frequencyBox, Fintype.card_piFinset, Int.card_Icc]
  have h : ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 := by omega
  rw [h]
  simp

theorem support_cosineFourierPolynomial_subset (p : MvPolynomial (Fin n) ℝ) (D : ℕ)
    (hD : p.totalDegree ≤ D) : (cosineFourierPolynomial p).support ⊆ frequencyBox n D := by
  intro ω hω
  apply (mem_frequencyBox D ω).2
  intro i
  exact (abs_frequency_le_totalDegree p ω (Finsupp.mem_support_iff.mp hω) i).trans
    (by exact_mod_cast hD)

theorem card_support_cosineFourierPolynomial_le (p : MvPolynomial (Fin n) ℝ) (D : ℕ)
    (hD : p.totalDegree ≤ D) : (cosineFourierPolynomial p).support.card ≤ (2 * D + 1) ^ n := by
  rw [← card_frequencyBox]
  exact Finset.card_le_card (support_cosineFourierPolynomial_subset p D hD)

theorem continuous_complexCosineLift (p : MvPolynomial (Fin n) ℝ) :
    Continuous (complexCosineLift p) :=
  Complex.continuous_ofReal.comp (continuous_cosineLift p)

theorem norm_complexCosineLift_le_polySupNorm (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) : ‖complexCosineLift p y‖ ≤ polySupNorm p := by
  simpa only [complexCosineLift, Complex.norm_real, Real.norm_eq_abs] using
    abs_cosineLift_le_polySupNorm p y

@[simp] theorem complexCosineLift_sub_C (p : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (y : UnitAddTorus (Fin n)) :
    complexCosineLift (p - MvPolynomial.C c) y = complexCosineLift p y - c := by
  simp [complexCosineLift]

theorem fourierL1Norm_nonneg (f : UnitAddTorus (Fin n) → ℂ) : 0 ≤ fourierL1Norm f :=
  tsum_nonneg (fun _ ↦ norm_nonneg _)

theorem mFourierCoeff_complexCosineLift_eq_zero_of_not_mem (p : MvPolynomial (Fin n) ℝ)
    (D : ℕ) (hD : p.totalDegree ≤ D) (ω : Fin n → ℤ) (hω : ω ∉ frequencyBox n D) :
    mFourierCoeff (complexCosineLift p) ω = 0 := by
  rw [mFourierCoeff_complexCosineLift]
  apply Finsupp.notMem_support_iff.mp
  exact fun h ↦ hω (support_cosineFourierPolynomial_subset p D hD h)

theorem polySupNorm_le_cubeFourierNorm (p : MvPolynomial (Fin n) ℝ) :
    polySupNorm p ≤ cubeFourierNorm p := by
  apply polySupNorm_le_of_cosineLift_bound
  intro y
  simpa only [complexCosineLift, Complex.norm_real, Real.norm_eq_abs] using
    norm_complexCosineLift_le_cubeFourierNorm p y

/-- Finite support, Cauchy--Schwarz, and probability-Haar Parseval give the norm conversion. -/
theorem cubeFourierNorm_le_sqrt_mul_polySupNorm (p : MvPolynomial (Fin n) ℝ)
    (D : ℕ) (hD : p.totalDegree ≤ D) :
    cubeFourierNorm p ≤ Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p := by
  have hM : 0 ≤ polySupNorm p :=
    (norm_nonneg _).trans (norm_complexCosineLift_le_polySupNorm p 0)
  rw [cubeFourierNorm_eq_l1Norm]
  calc FiniteFourierPolynomial.l1Norm (cosineFourierPolynomial p)
      ≤ Real.sqrt ((cosineFourierPolynomial p).support.card : ℝ) * polySupNorm p :=
        FiniteFourierPolynomial.l1Norm_le_sqrt_card_mul_bound
          (cosineFourierPolynomial p) (polySupNorm p) hM (by
            intro y
            rw [eval_cosineFourierPolynomial]
            exact norm_complexCosineLift_le_polySupNorm p y)
    _ ≤ Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p := by
      apply mul_le_mul_of_nonneg_right _ hM
      apply Real.sqrt_le_sqrt
      exact_mod_cast card_support_cosineFourierPolynomial_le p D hD

theorem centeredCubeFourierNorm_le_two_sqrt_mul_polySupNorm
    (p : MvPolynomial (Fin n) ℝ) (D : ℕ) (hD : p.totalDegree ≤ D) :
    centeredCubeFourierNorm p ≤
      2 * Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p := by
  calc centeredCubeFourierNorm p ≤ 2 * cubeFourierNorm p :=
      centeredCubeFourierNorm_le_two_mul p
    _ ≤ 2 * (Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * polySupNorm p) :=
      mul_le_mul_of_nonneg_left (cubeFourierNorm_le_sqrt_mul_polySupNorm p D hD) (by norm_num)
    _ = _ := by ring

theorem cubeFourierNorm_pos_of_cosineLift_ne_zero (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) (hy : cosineLift p y ≠ 0) : 0 < cubeFourierNorm p := by
  apply (abs_pos.mpr hy).trans_le
  simpa only [complexCosineLift, Complex.norm_real, Real.norm_eq_abs] using
    norm_complexCosineLift_le_cubeFourierNorm p y

theorem centeredCubeFourierNorm_pos_of_pos (p : MvPolynomial (Fin n) ℝ)
    (y : UnitAddTorus (Fin n)) (hy : 0 < centeredCosineLift p y) :
    0 < centeredCubeFourierNorm p := by
  apply cubeFourierNorm_pos_of_cosineLift_ne_zero (p - MvPolynomial.C (polyMin p)) y
  rw [cosineLift_sub_polyMin]
  exact hy.ne'

end OptimalConvergenceRates.StretchedExponentialConvergence
