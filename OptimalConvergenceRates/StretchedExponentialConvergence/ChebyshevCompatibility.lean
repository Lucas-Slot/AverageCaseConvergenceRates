import OptimalConvergenceRates.StretchedExponentialConvergence.FourierNorm
import OptimalConvergenceRates.Chebyshev.Chebyshev

/-!
# Compatibility with the existing product-Chebyshev expansion

The coefficients `chebyCoeff` refer to the unnormalized product basis `T_κ`.
Each such basis element has Fourier norm one; its frequencies have absolute
multiindex `κ`. Thus the Fourier norm is the sum of absolute Chebyshev coefficients.
-/

open Finset UnitAddTorus
open scoped ComplexConjugate

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

namespace FiniteFourierPolynomial

theorem eval_sum {ι : Type*} (s : Finset ι) (q : ι → FiniteFourierPolynomial n)
    (y : UnitAddTorus (Fin n)) : eval (∑ i ∈ s, q i) y = ∑ i ∈ s, eval (q i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem eval_smul (c : ℂ) (q : FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    eval (c • q) y = c * eval q y := by
  unfold eval
  rw [Finsupp.sum_smul_index (fun ω ↦ zero_mul _)]
  simp only [mul_assoc]
  exact (Finsupp.mul_sum _ _).symm

theorem eval_injective : Function.Injective (eval (n := n)) := by
  intro q r h
  ext ω
  rw [← mFourierCoeff_eval q ω, h, mFourierCoeff_eval]

end FiniteFourierPolynomial

/-- Absolute multiindex of an integer frequency. -/
def frequencyAbs (ω : Fin n → ℤ) : Fin n → ℕ := fun i ↦ (ω i).natAbs

/-- A choice of sign for each coordinate of a nonnegative frequency. -/
def signedChebyshevFrequency (κ : Fin n → ℕ) (ε : Fin n → Bool) : Fin n → ℤ :=
  fun i ↦ if ε i then (κ i : ℤ) else -(κ i : ℤ)

@[simp] theorem frequencyAbs_signedChebyshevFrequency (κ : Fin n → ℕ) (ε : Fin n → Bool) :
    frequencyAbs (signedChebyshevFrequency κ ε) = κ := by
  funext i
  simp only [frequencyAbs, signedChebyshevFrequency]
  split <;> simp

/-- The signed average giving the Fourier expansion of a product-Chebyshev polynomial. -/
def chebyshevFourierPolynomial (κ : Fin n → ℕ) : FiniteFourierPolynomial n :=
  ∑ ε : Fin n → Bool,
    Finsupp.single (signedChebyshevFrequency κ ε) (Complex.ofReal ((1 / 2 : ℝ) ^ n))

theorem chebyshevFourierPolynomial_eq_zero_of_abs_ne (κ : Fin n → ℕ) (ω : Fin n → ℤ)
    (h : frequencyAbs ω ≠ κ) : chebyshevFourierPolynomial κ ω = 0 := by
  classical
  simp only [chebyshevFourierPolynomial, Finsupp.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro ε hε
  rw [Finsupp.single_eq_of_ne]
  intro heq
  apply h
  rw [heq, frequencyAbs_signedChebyshevFrequency]

theorem chebyshevFourierPolynomial_re_nonneg (κ : Fin n → ℕ) (ω : Fin n → ℤ) :
    0 ≤ (chebyshevFourierPolynomial κ ω).re := by
  classical
  simp only [chebyshevFourierPolynomial, Finsupp.coe_finsetSum, Finset.sum_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro ε hε
  simp only [Finsupp.single_apply]
  split_ifs
  · change 0 ≤ (1 / 2 : ℝ) ^ n
    positivity
  · exact le_refl 0

theorem chebyshevFourierPolynomial_im_eq_zero (κ : Fin n → ℕ) (ω : Fin n → ℤ) :
    (chebyshevFourierPolynomial κ ω).im = 0 := by
  classical
  simp only [chebyshevFourierPolynomial, Finsupp.coe_finsetSum, Finset.sum_apply, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro ε hε
  simp only [Finsupp.single_apply]
  split_ifs <;> rfl

theorem norm_chebyshevFourierPolynomial_apply (κ : Fin n → ℕ) (ω : Fin n → ℤ) :
    ‖chebyshevFourierPolynomial κ ω‖ = (chebyshevFourierPolynomial κ ω).re := by
  have heq : chebyshevFourierPolynomial κ ω = ((chebyshevFourierPolynomial κ ω).re : ℂ) := by
    apply Complex.ext <;> simp [chebyshevFourierPolynomial_im_eq_zero]
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (chebyshevFourierPolynomial_re_nonneg κ ω)]
  rfl

theorem half_fourier_add_neg (a : ℤ) (y : UnitAddCircle) :
    (1 / 2 : ℂ) * fourier a y + (1 / 2 : ℂ) * fourier (-a) y = ((fourier a y).re : ℂ) := by
  rw [fourier_neg]
  apply Complex.ext <;> simp
  ring

theorem eval_chebyshevFourierPolynomial (κ : Fin n → ℕ) (y : UnitAddTorus (Fin n)) :
    (chebyshevFourierPolynomial κ).eval y = ∏ i, ((fourier (κ i) (y i)).re : ℂ) := by
  rw [chebyshevFourierPolynomial, FiniteFourierPolynomial.eval_sum]
  simp only [FiniteFourierPolynomial.eval_single, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  have hprod : ∀ ε : Fin n → Bool,
      (1 / 2 : ℂ) ^ n * mFourier (signedChebyshevFrequency κ ε) y =
        ∏ i, ((1 / 2 : ℂ) * fourier (if ε i then (κ i : ℤ) else -(κ i : ℤ)) (y i)) := by
    intro ε
    simp only [mFourier, ContinuousMap.coe_mk, signedChebyshevFrequency,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    (1 / 2 : ℂ) * fourier (if b then (κ i : ℤ) else -(κ i : ℤ)) (y i))]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_comm] using
    half_fourier_add_neg (κ i) (y i)

theorem periodicCosineLift_chebyshevMulti (κ : Fin n → ℕ) (y : Fin n → ℝ) :
    periodicCosineLift (chebyshevMulti κ) y =
      ∏ i, Real.cos ((κ i : ℝ) * (2 * Real.pi * y i)) :=
  eval_chebyshevMulti_cos κ (fun i ↦ 2 * Real.pi * y i)

theorem fourier_natCast_coe_re (a : ℕ) (t : ℝ) :
    (fourier (a : ℤ) (t : UnitAddCircle)).re = Real.cos ((a : ℝ) * (2 * Real.pi * t)) := by
  rw [fourier_coe_apply]
  simp [Complex.exp_re]
  congr 1
  ring

theorem eval_chebyshevFourierPolynomial_eq_complexCosineLift (κ : Fin n → ℕ)
    (x : UnitAddTorus (Fin n)) :
    (chebyshevFourierPolynomial κ).eval x = complexCosineLift (chebyshevMulti κ) x := by
  choose y hy using (fun i ↦ QuotientAddGroup.mk_surjective (x i))
  have hyall : (fun i ↦ (y i : UnitAddCircle)) = x := funext hy
  rw [← hyall, eval_chebyshevFourierPolynomial]
  simp only [complexCosineLift, cosineLift_coe, periodicCosineLift_chebyshevMulti,
    Complex.ofReal_prod, fourier_natCast_coe_re]

theorem chebyshevFourierPolynomial_eq_cosineFourierPolynomial (κ : Fin n → ℕ) :
    chebyshevFourierPolynomial κ = cosineFourierPolynomial (chebyshevMulti κ) := by
  apply FiniteFourierPolynomial.eval_injective
  funext y
  rw [eval_chebyshevFourierPolynomial_eq_complexCosineLift, eval_cosineFourierPolynomial]

theorem l1Norm_chebyshevFourierPolynomial (κ : Fin n → ℕ) :
    (chebyshevFourierPolynomial κ).l1Norm = 1 := by
  unfold FiniteFourierPolynomial.l1Norm Finsupp.sum
  simp_rw [norm_chebyshevFourierPolynomial_apply]
  rw [← Complex.re_sum]
  have heval : (chebyshevFourierPolynomial κ).eval (fun _ ↦ 0) =
      ∑ ω ∈ (chebyshevFourierPolynomial κ).support, chebyshevFourierPolynomial κ ω := by
    simp [FiniteFourierPolynomial.eval, Finsupp.sum, mFourier]
  rw [← heval, eval_chebyshevFourierPolynomial]
  simp

@[simp] theorem cubeFourierNorm_chebyshevMulti (κ : Fin n → ℕ) :
    cubeFourierNorm (chebyshevMulti κ) = 1 := by
  rw [cubeFourierNorm_eq_l1Norm, ← chebyshevFourierPolynomial_eq_cosineFourierPolynomial,
    l1Norm_chebyshevFourierPolynomial]

theorem norm_sum_chebyshevFourierPolynomial_apply (s : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℝ) (ω : Fin n → ℤ) :
    ‖(∑ κ ∈ s, (c κ : ℂ) • chebyshevFourierPolynomial κ) ω‖ =
      ∑ κ ∈ s, |c κ| * ‖chebyshevFourierPolynomial κ ω‖ := by
  classical
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hzero : ∀ κ, κ ≠ frequencyAbs ω → chebyshevFourierPolynomial κ ω = 0 :=
    fun κ hκ ↦ chebyshevFourierPolynomial_eq_zero_of_abs_ne κ ω hκ.symm
  by_cases hmem : frequencyAbs ω ∈ s
  · rw [Finset.sum_eq_single_of_mem (frequencyAbs ω) hmem
      (fun κ hκ hne ↦ by rw [hzero κ hne, mul_zero])]
    rw [Finset.sum_eq_single_of_mem (frequencyAbs ω) hmem
      (fun κ hκ hne ↦ by rw [hzero κ hne, norm_zero, mul_zero])]
    simp
  · have hz : ∀ κ ∈ s, chebyshevFourierPolynomial κ ω = 0 := by
      intro κ hκ
      exact hzero κ (fun heq ↦ hmem (heq ▸ hκ))
    rw [Finset.sum_eq_zero (fun κ hκ ↦ by rw [hz κ hκ, mul_zero]), norm_zero]
    symm
    exact Finset.sum_eq_zero fun κ hκ ↦ by rw [hz κ hκ, norm_zero, mul_zero]

theorem l1Norm_sum_chebyshevFourierPolynomial (s : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℝ) :
    (∑ κ ∈ s, (c κ : ℂ) • chebyshevFourierPolynomial κ).l1Norm =
      ∑ κ ∈ s, |c κ| := by
  rw [FiniteFourierPolynomial.l1Norm_eq_tsum]
  simp_rw [norm_sum_chebyshevFourierPolynomial_apply]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro κ hκ
    rw [Summable.tsum_mul_left _ (FiniteFourierPolynomial.summable_norm _),
      ← FiniteFourierPolynomial.l1Norm_eq_tsum, l1Norm_chebyshevFourierPolynomial, mul_one]
  · intro κ hκ
    exact (FiniteFourierPolynomial.summable_norm (chebyshevFourierPolynomial κ)).mul_left _

theorem cosineFourierPolynomial_chebyshev_expansion (r : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ r) :
    cosineFourierPolynomial p = ∑ κ ∈ multiIndices n r,
      (chebyCoeff n r p κ : ℂ) • chebyshevFourierPolynomial κ := by
  apply FiniteFourierPolynomial.eval_injective
  funext y
  rw [eval_cosineFourierPolynomial, FiniteFourierPolynomial.eval_sum]
  simp only [FiniteFourierPolynomial.eval_smul,
    eval_chebyshevFourierPolynomial_eq_complexCosineLift]
  have heval := congrArg (MvPolynomial.eval (torusCosineMap y)) (chebyshev_expansion r p hp)
  simpa only [map_sum, map_mul, MvPolynomial.eval_C, Complex.ofReal_sum, Complex.ofReal_mul,
    complexCosineLift, cosineLift] using congrArg Complex.ofReal heval

/-- The integral Fourier norm is exactly the unnormalized product-Chebyshev coefficient norm. -/
theorem cubeFourierNorm_eq_sum_abs_chebyCoeff (r : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ r) :
    cubeFourierNorm p = ∑ κ ∈ multiIndices n r, |chebyCoeff n r p κ| := by
  rw [cubeFourierNorm_eq_l1Norm, cosineFourierPolynomial_chebyshev_expansion r p hp,
    l1Norm_sum_chebyshevFourierPolynomial]

/-- The Chebyshev coefficient norm is independent of every sufficiently large cutoff. -/
theorem sum_abs_chebyCoeff_eq_of_totalDegree_le (p : MvPolynomial (Fin n) ℝ)
    {r s : ℕ} (hr : p.totalDegree ≤ r) (hs : p.totalDegree ≤ s) :
    (∑ κ ∈ multiIndices n r, |chebyCoeff n r p κ|) =
      ∑ κ ∈ multiIndices n s, |chebyCoeff n s p κ| := by
  rw [← cubeFourierNorm_eq_sum_abs_chebyCoeff r p hr,
    ← cubeFourierNorm_eq_sum_abs_chebyCoeff s p hs]

/-- The same interpretation for the polynomial centered at its cube minimum. -/
theorem centeredCubeFourierNorm_eq_sum_abs_chebyCoeff (r : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ r) :
    centeredCubeFourierNorm p =
      ∑ κ ∈ multiIndices n r, |chebyCoeff n r (p - MvPolynomial.C (polyMin p)) κ| := by
  apply cubeFourierNorm_eq_sum_abs_chebyCoeff
  have heq : p - MvPolynomial.C (polyMin p) = p + MvPolynomial.C (-polyMin p) := by
    rw [map_neg, sub_eq_add_neg]
  rw [heq]
  exact (MvPolynomial.totalDegree_add p (MvPolynomial.C (-polyMin p))).trans
    (by simpa only [MvPolynomial.totalDegree_C, _root_.max_zero] using hp)

end OptimalConvergenceRates.StretchedExponentialConvergence
