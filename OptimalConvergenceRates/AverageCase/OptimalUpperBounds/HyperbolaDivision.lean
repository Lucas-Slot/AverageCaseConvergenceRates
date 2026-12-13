import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicWienerDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaUniqueness

/-! Division by XY+a on a bidisk with a bound independent of the hyperbola.
If both the function and its normal derivative vanish on the smooth conic,
two such divisions give the square divisor with Wiener norm at most four. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerEval_shift (i : ℕ × ℕ) (g : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerShift i g) z = bidiskMonomial i z * wienerEval g z := by
  rw [← wienerMul_monomial, wienerEval_mul _ _ hz, ← wienerCharacter_eval _ hz]
  rw [show wienerCharacter z hz (seriesMonomial i) = bidiskMonomial i z from coefficientSeriesLift_monomial ..]

private theorem conic_remainder_axes (g : BidiskWiener) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let r := wienerRemainder (1,1) g
    wienerEval r (x,y) = wienerEval r (x,0)+wienerEval r (0,y)-wienerEval r (0,0) := by
  intro r
  let R := wienerRemainder (1,1)
  let E := wienerCharacter (x,y) (max_le hx hy)
  let A := wienerCharacter (x,0) (max_le hx (by simp))
  let B := wienerCharacter (0,y) (max_le (by simp) hy)
  let O := wienerCharacter (0,0) (by simp)
  have he (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) (i : ℕ × ℕ) :
      wienerCharacter z hz (seriesMonomial i) = bidiskMonomial i z := coefficientSeriesLift_monomial ..
  have H : E.comp R = (A+B-O).comp R := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [R, E, A, B, O, he, bidiskMonomial, Prod.le_def]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L g) H

private theorem conic_division_eval (F : BidiskWiener) {a : ℝ} (ha : |a| ≤ 1/2)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let q := conicDivisionOperator (1,1) (0,0) a F
    let r := conicRemainderOperator (1,1) (0,0) a F
    wienerEval F (x,y) = (x*y+a)*wienerEval q (x,y)+wienerEval r (x,y) := by
  intro q r
  let z := (x,y)
  have hz : ‖z‖ ≤ 1 := max_le hx hy
  have H := congrArg (wienerCharacter z hz) (conic_division (1,1) (0,0) ha F).1
  simp only [map_add, map_smul, wienerCharacter_eval, wienerEval_shift _ _ hz] at H
  change x^1*y^1*wienerEval q z+a • ((x^0*y^0)*wienerEval q z)+wienerEval r z = _ at H
  simpa only [add_mul, pow_one, pow_zero, one_mul, Complex.real_smul] using H.symm

theorem hyperbola_division (F : BidiskWiener) {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| ≤ 1/2)
    (hvan : ∀ x : ℂ, |a| < ‖x‖ → ‖x‖ < 1 → wienerEval F (x,-(a:ℂ)/x) = 0) :
    let q := conicDivisionOperator (1,1) (0,0) a F
    ‖q‖ ≤ 2*‖F‖ ∧ ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      wienerEval F (x,y) = (x*y+a)*wienerEval q (x,y) := by
  intro q
  refine ⟨(conic_division (1,1) (0,0) ha F).2.2.1, ?_⟩
  let r := conicRemainderOperator (1,1) (0,0) a F
  let A (x : ℂ) := wienerEval r (x,0)
  let B (y : ℂ) := wienerEval r (0,0) - wienerEval r (0,y)
  have haxes (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : wienerEval r (x,y) = A x-B y := by
    have H := conic_remainder_axes (F-a • wienerShift (0,0) q) hx hy
    change wienerEval r (x,y) = wienerEval r (x,0)+wienerEval r (0,y)-wienerEval r (0,0) at H
    rw [H]; dsimp only [A, B]; ring
  have ha' : ‖-(a : ℂ)‖ = |a| := by simp
  have zeroArg : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha₀)
  have H := hyperbola_disk_pieces (A := A) (B := B) (a := -(a : ℂ)) (C := 2*‖r‖)
    zeroArg (by rw [ha']; linarith)
    (fun z hz ↦ (wienerEval_analytic r _ (mem_ball_zero_iff.mpr (max_lt hz (by simp)))).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun z : ℂ ↦ (z,0)) z by fun_prop))
    (fun z hz ↦ (differentiableAt_const _).sub
      ((wienerEval_analytic r _ (mem_ball_zero_iff.mpr (max_lt (by simp) hz))).differentiableAt.comp z
        (show DifferentiableAt ℂ (fun z : ℂ ↦ (0,z)) z by fun_prop)))
    (fun z hz ↦ (wienerEval_norm r (max_le hz.le (by simp))).trans (by linarith [norm_nonneg r]))
    (fun z hz ↦ (norm_sub_le ..).trans ((add_le_add (wienerEval_norm r (z := (0,0)) (by simp))
      (wienerEval_norm r (max_le (by simp) hz.le))).trans_eq (by ring))) (by
        intro z hlow hz
        rw [ha'] at hlow
        have hzp := (abs_nonneg a).trans_lt hlow
        have hy : ‖-(a:ℂ)/z‖ < 1 := by rw [norm_div, ha', div_lt_one hzp]; exact hlow
        have hh := conic_division_eval F ha hz.le hy.le
        have hconic : z*(-(a:ℂ)/z)+a = 0 := by field_simp [norm_pos_iff.mp hzp]; ring
        change wienerEval F (z,-(a:ℂ)/z) = (z*(-(a:ℂ)/z)+a)*wienerEval q _+wienerEval r _ at hh
        rw [hvan z hlow hz, hconic, zero_mul, zero_add, haxes _ _ hz.le hy.le] at hh
        exact sub_eq_zero.mp hh.symm)
  intro x y hx hy
  have hh := conic_division_eval F ha hx.le hy.le
  change _ = _+wienerEval r (x,y) at hh
  rwa [haxes _ _ hx.le hy.le, H x y hx hy, sub_self, add_zero] at hh

theorem hyperbola_double_division (F : BidiskWiener) {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| ≤ 1/2)
    (hvan : ∀ x : ℂ, |a| < ‖x‖ → ‖x‖ < 1 → wienerEval F (x,-(a:ℂ)/x) = 0)
    (hder : ∀ x : ℂ, |a| < ‖x‖ → ‖x‖ < 1 → deriv (fun y ↦ wienerEval F (x,y)) (-(a:ℂ)/x) = 0) :
    ∃ q : BidiskWiener, ‖q‖ ≤ 4*‖F‖ ∧ ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      wienerEval F (x,y) = (x*y+a)^2*wienerEval q (x,y) := by
  let g := conicDivisionOperator (1,1) (0,0) a F
  obtain ⟨hg, hfg⟩ := hyperbola_division F ha₀ ha hvan
  have hgv (x : ℂ) (hlow : |a| < ‖x‖) (hx : ‖x‖ < 1) : wienerEval g (x,-(a:ℂ)/x) = 0 := by
    let z := -(a:ℂ)/x
    have hxp := (abs_nonneg a).trans_lt hlow
    have hxn := norm_pos_iff.mp hxp
    have hz : ‖z‖ < 1 := by dsimp [z]; rw [norm_div, norm_neg, Complex.norm_real, div_lt_one hxp]; exact hlow
    have hconic : x*z+a = 0 := by dsimp [z]; field_simp [hxn]; ring
    have hdg : DifferentiableAt ℂ (fun y ↦ wienerEval g (x,y)) z :=
      (wienerEval_analytic g _ (mem_ball_zero_iff.mpr (max_lt hx hz))).differentiableAt.comp z
        (show DifferentiableAt ℂ (fun y : ℂ ↦ (x,y)) z by fun_prop)
    have hlin : HasDerivAt (fun y : ℂ ↦ x*y+a) x z := by simpa using ((hasDerivAt_id z).const_mul x).add_const (a:ℂ)
    have hd := hlin.mul hdg.hasDerivAt
    have he : (fun y ↦ wienerEval F (x,y)) =ᶠ[𝓝 z] fun y ↦ (x*y+a)*wienerEval g (x,y) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with y hy using hfg x y hx hy
    have eq := (hd.congr_of_eventuallyEq he).deriv
    rw [hder x hlow hx] at eq
    simpa [hconic, hxn] using eq.symm
  obtain ⟨hq, hqg⟩ := hyperbola_division g ha₀ ha hgv
  refine ⟨_, hq.trans (by linarith only [hg]), ?_⟩
  intro x y hx hy
  rw [hfg x y hx hy, show wienerEval g (x,y) = _ from hqg x y hx hy]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
