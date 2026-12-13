import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth building blocks for quantitative Gevrey cutoffs

Using odd integer powers of `expNegInvGlue` gives an explicit family of flat
functions. The transition denominator has a uniform, explicit positive lower bound.
The all-order Gevrey bounds are a separate obligation from these smoothness facts.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- A flat exponential with integer steepness parameter. Odd steepness is used for cutoffs. -/
def flatPower (a : ℕ) (x : ℝ) : ℝ := expNegInvGlue (x ^ a)

theorem flatPower_nonneg (a : ℕ) (x : ℝ) : 0 ≤ flatPower a x :=
  expNegInvGlue.nonneg _

theorem flatPower_pos {a : ℕ} {x : ℝ} (hx : 0 < x) : 0 < flatPower a x :=
  expNegInvGlue.pos_of_pos (pow_pos hx a)

theorem flatPower_zero_of_nonpos {a : ℕ} (ha : Odd a) {x : ℝ} (hx : x ≤ 0) :
    flatPower a x = 0 :=
  expNegInvGlue.zero_of_nonpos (ha.pow_nonpos hx)

theorem flatPower_le_one (a : ℕ) (x : ℝ) : flatPower a x ≤ 1 := by
  unfold flatPower expNegInvGlue
  split_ifs with h
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge h)))

theorem contDiff_flatPower (a : ℕ) (k : ℕ∞) : ContDiff ℝ k (flatPower a) :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow a)

theorem flatPower_half (a : ℕ) : flatPower a (1 / 2) = Real.exp (-(2 : ℝ) ^ a) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ a := pow_pos (by norm_num) a
  simp only [flatPower, expNegInvGlue, ite_eq_right (not_le.mpr hpos), ← inv_pow]
  norm_num

/-- Above one half, the flat exponential has a specified positive lower bound. -/
theorem flatPower_lower_of_half_le (a : ℕ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.exp (-(2 : ℝ) ^ a) ≤ flatPower a x := by
  rw [← flatPower_half a]
  exact expNegInvGlue.monotone (pow_le_pow_left₀ (by norm_num) hx a)

/-- Explicit lower bound for the transition denominator, valid on the whole real line. -/
theorem flatPower_denom_lower (a : ℕ) (x : ℝ) :
    Real.exp (-(2 : ℝ) ^ a) ≤ flatPower a x + flatPower a (1 - x) := by
  rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
  · exact (flatPower_lower_of_half_le a hx).trans
      (le_add_of_nonneg_right (flatPower_nonneg a (1 - x)))
  · exact (flatPower_lower_of_half_le a (by linarith : 1 / 2 ≤ 1 - x)).trans
      (le_add_of_nonneg_left (flatPower_nonneg a x))

theorem flatPower_denom_pos (a : ℕ) (x : ℝ) :
    0 < flatPower a x + flatPower a (1 - x) :=
  (Real.exp_pos _).trans_le (flatPower_denom_lower a x)

/-- A normalized smooth step with a quantitatively bounded denominator. -/
def flatTransition (a : ℕ) (x : ℝ) : ℝ :=
  flatPower a x / (flatPower a x + flatPower a (1 - x))

theorem flatTransition_nonneg (a : ℕ) (x : ℝ) : 0 ≤ flatTransition a x :=
  div_nonneg (flatPower_nonneg a x) (flatPower_denom_pos a x).le

theorem flatTransition_le_one (a : ℕ) (x : ℝ) : flatTransition a x ≤ 1 :=
  (div_le_one (flatPower_denom_pos a x)).mpr
    (le_add_of_nonneg_right (flatPower_nonneg a (1 - x)))

theorem flatTransition_zero_of_nonpos {a : ℕ} (ha : Odd a) {x : ℝ} (hx : x ≤ 0) :
    flatTransition a x = 0 := by
  simp [flatTransition, flatPower_zero_of_nonpos ha hx]

theorem flatTransition_one_of_one_le {a : ℕ} (ha : Odd a) {x : ℝ} (hx : 1 ≤ x) :
    flatTransition a x = 1 := by
  rw [flatTransition, flatPower_zero_of_nonpos ha (by linarith : 1 - x ≤ 0), add_zero]
  exact div_self (ne_of_gt (flatPower_pos (by linarith : 0 < x)))

theorem contDiff_flatTransition (a : ℕ) (k : ℕ∞) : ContDiff ℝ k (flatTransition a) :=
  (contDiff_flatPower a k).div
    ((contDiff_flatPower a k).add
      ((contDiff_flatPower a k).comp (contDiff_const.sub contDiff_id)))
    (fun x ↦ (flatPower_denom_pos a x).ne')

/-- A compactly supported cutoff equal to one on the prescribed inner interval. -/
def flatBump (a : ℕ) (inner outer x : ℝ) : ℝ :=
  flatTransition a ((x + outer) / (outer - inner)) *
    flatTransition a ((outer - x) / (outer - inner))

theorem flatBump_nonneg (a : ℕ) (inner outer x : ℝ) : 0 ≤ flatBump a inner outer x :=
  mul_nonneg (flatTransition_nonneg _ _) (flatTransition_nonneg _ _)

theorem flatBump_le_one (a : ℕ) (inner outer x : ℝ) : flatBump a inner outer x ≤ 1 := by
  exact (mul_le_mul (flatTransition_le_one _ _) (flatTransition_le_one _ _)
    (flatTransition_nonneg _ _) zero_le_one).trans_eq (one_mul _)

theorem contDiff_flatBump (a : ℕ) (inner outer : ℝ) (k : ℕ∞) :
    ContDiff ℝ k (flatBump a inner outer) :=
  ((contDiff_flatTransition a k).comp
    ((contDiff_id.add contDiff_const).div_const _)).mul
      ((contDiff_flatTransition a k).comp
        ((contDiff_const.sub contDiff_id).div_const _))

theorem flatBump_one_of_mem_inner {a : ℕ} (ha : Odd a) {inner outer x : ℝ}
    (hio : inner < outer) (hx : x ∈ Set.Icc (-inner) inner) :
    flatBump a inner outer x = 1 := by
  have hden : 0 < outer - inner := sub_pos.mpr hio
  have hl : 1 ≤ (x + outer) / (outer - inner) :=
    (le_div_iff₀ hden).mpr (by linarith [hx.1])
  have hr : 1 ≤ (outer - x) / (outer - inner) :=
    (le_div_iff₀ hden).mpr (by linarith [hx.2])
  simp [flatBump, flatTransition_one_of_one_le ha hl, flatTransition_one_of_one_le ha hr]

theorem flatBump_zero_of_le_neg_outer {a : ℕ} (ha : Odd a) {inner outer x : ℝ}
    (hio : inner < outer) (hx : x ≤ -outer) : flatBump a inner outer x = 0 := by
  have harg : (x + outer) / (outer - inner) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hio).le
  simp [flatBump, flatTransition_zero_of_nonpos ha harg]

theorem flatBump_zero_of_outer_le {a : ℕ} (ha : Odd a) {inner outer x : ℝ}
    (hio : inner < outer) (hx : outer ≤ x) : flatBump a inner outer x = 0 := by
  have harg : (outer - x) / (outer - inner) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hio).le
  simp [flatBump, flatTransition_zero_of_nonpos ha harg]

end OptimalConvergenceRates.StretchedExponentialConvergence
