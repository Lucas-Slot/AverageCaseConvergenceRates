import OptimalConvergenceRates.StretchedExponentialConvergence.FourierTruncation
import OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.OrderConventions

/-!
# Fourier approximation certificates

Finite squared-modulus approximations have an explicit residual coefficient norm.
The frequency-box cardinality converts uniform residual error to that norm, and
the finite trigonometric bridge produces a certificate at order `2*n*s`.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open UnitAddTorus

variable {n N s : ℕ}

/-- The finite residual after subtracting the squared moduli of the approximation roots. -/
def fourierSquareResidual (p : MvPolynomial (Fin n) ℝ)
    (q : Fin N → FiniteFourierPolynomial n) : FiniteFourierPolynomial n :=
  cosineFourierPolynomial p - ∑ a, (q a).normSquare

theorem eval_fourierSquareResidual (p : MvPolynomial (Fin n) ℝ)
    (q : Fin N → FiniteFourierPolynomial n) (y : UnitAddTorus (Fin n)) :
    (fourierSquareResidual p q).eval y =
      ((cosineLift p y - ∑ a, ‖(q a).eval y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [fourierSquareResidual, FiniteFourierPolynomial.eval_sub,
    FiniteFourierPolynomial.eval_finset_sum, FiniteFourierPolynomial.eval_normSquare,
    eval_cosineFourierPolynomial, complexCosineLift, Complex.ofReal_sub, Complex.ofReal_sum]

theorem support_fourierSquareResidual_subset (p : MvPolynomial (Fin n) ℝ)
    (q : Fin N → FiniteFourierPolynomial n) (hp : p.totalDegree ≤ 2 * s)
    (hq : ∀ a, (q a).support ⊆ frequencyBox n s) :
    (fourierSquareResidual p q).support ⊆ frequencyBox n (2 * s) := by
  intro ω hω
  by_contra hout
  have hpzero : cosineFourierPolynomial p ω = 0 := Finsupp.notMem_support_iff.mp
    (fun h ↦ hout (support_cosineFourierPolynomial_subset p (2 * s) hp h))
  have hqzero (a : Fin N) : (q a).normSquare ω = 0 := Finsupp.notMem_support_iff.mp
    (fun h ↦ hout (FiniteFourierPolynomial.support_normSquare_subset_box (hq a) h))
  exact Finsupp.mem_support_iff.mp hω (by simp [fourierSquareResidual, hpzero, hqzero])

/-- Squaring costs the sum of the two norms in a pointwise approximation estimate. -/
theorem abs_norm_sq_sub_norm_sq_le (z w : ℂ) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ (‖z‖ + ‖w‖) * ‖z - w‖ := by
  calc
    _ = (‖z‖ + ‖w‖) * |‖z‖ - ‖w‖| := by
      rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) (by positivity)

/-- A factor approximation with norm budget `C` and error budget `T` controls the residual. -/
theorem norm_fourierSquareResidual_le (p : MvPolynomial (Fin n) ℝ)
    (g : Fin N → UnitAddTorus (Fin n) → ℂ) (q : Fin N → FiniteFourierPolynomial n)
    (C T : Fin N → ℝ) (hC : ∀ a, 0 ≤ C a)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hg : ∀ a y, ‖g a y‖ ≤ C a) (hq : ∀ a y, ‖(q a).eval y‖ ≤ C a)
    (herr : ∀ a y, ‖g a y - (q a).eval y‖ ≤ T a) (y : UnitAddTorus (Fin n)) :
    ‖(fourierSquareResidual p q).eval y‖ ≤ 2 * ∑ a, C a * T a := by
  rw [eval_fourierSquareResidual, Complex.norm_real, Real.norm_eq_abs, hfactor,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  calc
    _ ≤ (‖g a y‖ + ‖(q a).eval y‖) * ‖g a y - (q a).eval y‖ :=
      abs_norm_sq_sub_norm_sq_le _ _
    _ ≤ (2 * C a) * T a := mul_le_mul
      (by linarith [hg a y, hq a y]) (herr a y) (norm_nonneg _)
      (mul_nonneg (by norm_num) (hC a))
    _ = _ := by ring

/-- The finite box converts a pointwise bound to an explicit coefficient-norm bound. -/
theorem l1Norm_le_box_card_mul_bound (e : FiniteFourierPolynomial n) (D : ℕ) (M : ℝ)
    (hsupport : e.support ⊆ frequencyBox n D) (hM : 0 ≤ M)
    (he : ∀ y, ‖e.eval y‖ ≤ M) :
    e.l1Norm ≤ Real.sqrt (((2 * D + 1) ^ n : ℕ) : ℝ) * M := by
  apply (FiniteFourierPolynomial.l1Norm_le_sqrt_card_mul_bound e M hM he).trans
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) hM
  exact_mod_cast (Finset.card_le_card hsupport).trans_eq (card_frequencyBox n D)

/-- Raise the added constant in a preordering certificate by a nonnegative amount. -/
theorem boxPreordering_add_constant_mono {p : MvPolynomial (Fin n) ℝ} {r : ℕ}
    {a b : ℝ} (hp : p + MvPolynomial.C a ∈ BoxPreordering n r) (hab : a ≤ b) :
    p + MvPolynomial.C b ∈ BoxPreordering n r := by
  have h := BoxPreordering_add hp
    (QuarticConvergence.nonneg_const_mem_BoxPreordering (sub_nonneg.mpr hab) n r)
  simpa only [add_assoc, ← map_add, add_sub_cancel] using h

/-- A uniform finite factor approximation gives an explicit cube-preordering certificate. -/
theorem factor_approximation_to_boxPreordering (p : MvPolynomial (Fin n) ℝ)
    (g : Fin N → UnitAddTorus (Fin n) → ℂ) (q : Fin N → FiniteFourierPolynomial n)
    (C T : Fin N → ℝ) (hC : ∀ a, 0 ≤ C a) (hT : ∀ a, 0 ≤ T a)
    (hp : p.totalDegree ≤ 2 * s) (hsupport : ∀ a, (q a).support ⊆ frequencyBox n s)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2)
    (hg : ∀ a y, ‖g a y‖ ≤ C a) (hq : ∀ a y, ‖(q a).eval y‖ ≤ C a)
    (herr : ∀ a y, ‖g a y - (q a).eval y‖ ≤ T a) :
    p + MvPolynomial.C (Real.sqrt (((4 * s + 1) ^ n : ℕ) : ℝ) *
      (2 * ∑ a, C a * T a)) ∈ BoxPreordering n (2 * n * s) := by
  let e := fourierSquareResidual p q
  have heSupport := support_fourierSquareResidual_subset p q hp hsupport
  have he : p + MvPolynomial.C e.l1Norm ∈ BoxPreordering n (2 * n * s) := by
    apply finiteFourier_approximation_to_boxPreordering p q e
    · intro a ω hω
      exact (mem_frequencyBox s ω).1 (hsupport a hω)
    · intro ω hω
      exact (mem_frequencyBox (2 * s) ω).1 (heSupport hω)
    · intro y
      simp only [e, eval_fourierSquareResidual, Complex.ofReal_im]
    · intro y
      simp only [e, eval_fourierSquareResidual, Complex.ofReal_re]
      have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      simp only [hnorm]
      ring
  apply boxPreordering_add_constant_mono he
  have hbound := l1Norm_le_box_card_mul_bound e (2 * s) (2 * ∑ a, C a * T a)
    heSupport (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun a _ ↦ mul_nonneg (hC a) (hT a))))
    (norm_fourierSquareResidual_le p g q C T hC hfactor hg hq herr)
  simpa only [show 2 * (2 * s) = 4 * s by omega] using hbound

/-- Fourier truncation of absolutely summable continuous factors yields an explicit certificate.
Every quantity in the added constant is an exact coefficient norm or tail mass. -/
theorem fourierTruncation_to_boxPreordering (p : MvPolynomial (Fin n) ℝ)
    (g : Fin N → C(UnitAddTorus (Fin n), ℂ))
    (hg : ∀ a, Summable (fun ω ↦ ‖mFourierCoeff (g a) ω‖))
    (hp : p.totalDegree ≤ 2 * s)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2) :
    p + MvPolynomial.C (Real.sqrt (((4 * s + 1) ^ n : ℕ) : ℝ) *
      (2 * ∑ a, fourierL1Norm (g a) * coefficientTailNorm (mFourierCoeff (g a)) s)) ∈
      BoxPreordering n (2 * n * s) := by
  apply factor_approximation_to_boxPreordering p (fun a ↦ g a)
    (fun a ↦ fourierTruncation (g a) s)
    (fun a ↦ fourierL1Norm (g a)) (fun a ↦ coefficientTailNorm (mFourierCoeff (g a)) s)
    (fun a ↦ fourierL1Norm_nonneg _) (fun a ↦ coefficientTailNorm_nonneg _ _) hp
    (fun a ↦ support_fourierTruncation_subset _ _) hfactor
    (fun a ↦ norm_le_fourierL1Norm (g a) (hg a))
    (fun a ↦ norm_eval_fourierTruncation_le (hg a) s)
    (fun a ↦ norm_sub_fourierTruncation_le (g a) (hg a) s)

/-- Budget form of the truncation certificate, ready for explicit derivative-tail estimates. -/
theorem fourierTruncation_to_boxPreordering_of_bounds (p : MvPolynomial (Fin n) ℝ)
    (g : Fin N → C(UnitAddTorus (Fin n), ℂ)) (C T : Fin N → ℝ)
    (hg : ∀ a, Summable (fun ω ↦ ‖mFourierCoeff (g a) ω‖))
    (hC : ∀ a, fourierL1Norm (g a) ≤ C a)
    (hT : ∀ a, coefficientTailNorm (mFourierCoeff (g a)) s ≤ T a)
    (hp : p.totalDegree ≤ 2 * s)
    (hfactor : ∀ y, cosineLift p y = ∑ a, ‖g a y‖ ^ 2) :
    p + MvPolynomial.C (Real.sqrt (((4 * s + 1) ^ n : ℕ) : ℝ) *
      (2 * ∑ a, C a * T a)) ∈ BoxPreordering n (2 * n * s) := by
  apply factor_approximation_to_boxPreordering p (fun a ↦ g a)
    (fun a ↦ fourierTruncation (g a) s) C T
    (fun a ↦ (fourierL1Norm_nonneg _).trans (hC a))
    (fun a ↦ (coefficientTailNorm_nonneg _ _).trans (hT a)) hp
    (fun a ↦ support_fourierTruncation_subset _ _) hfactor
    (fun a y ↦ (norm_le_fourierL1Norm (g a) (hg a) y).trans (hC a))
    (fun a y ↦ (norm_eval_fourierTruncation_le (hg a) s y).trans (hC a))
    (fun a y ↦ (norm_sub_fourierTruncation_le (g a) (hg a) s y).trans (hT a))

/-- The finite-cardinality loss is a polynomial prefactor of degree `n/2`. -/
theorem sqrt_residual_box_card_le (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (((4 * s + 1) ^ n : ℕ) : ℝ) ≤
      (5 : ℝ) ^ ((n : ℝ) / 2) * (s : ℝ) ^ ((n : ℝ) / 2) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc
    _ ≤ Real.sqrt ((5 * (s : ℝ)) ^ n) := by
      apply Real.sqrt_le_sqrt
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = (5 * (s : ℝ)) ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
      congr 1
      ring
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

end OptimalConvergenceRates.StretchedExponentialConvergence
