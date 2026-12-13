import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRoots
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerThinDisks
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskWienerFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! # A parameter-holomorphic horizontal quartic on the full thin bidisk -/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Sufficiently small transverse compression of a bounded real Wiener model extends
horizontal preparation to the whole bidisk. Both the monic quartic coefficients and the
unit vary holomorphically with the transverse parameter. -/
theorem horizontal_thin_monic_preparation (F : BidiskWiener) (r : DiskCompression)
    (hsmall : ‖wienerAxis true F - seriesMonomial (4,0)‖ + (r:ℝ)*‖F‖ ≤ 1/128) :
    ∃ (V : BidiskWiener) (a : ℂ → Fin 4 → ℂ),
      ‖V - seriesMonomial (0,0)‖ ≤ 1/64 ∧ AnalyticOnNhd ℂ a (ball 0 1) ∧
      (∀ y : ℂ, ‖y‖ ≤ 1 → (∀ i, ‖a y i‖ ≤ 1/64) ∧ ∀ i, conj (a (conj y) i) = a y i) ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        wienerEval (wienerThin true r F) (x,y) * wienerEval V (x,y) =
          x^4 + (a y 0 + x*a y 1 + x^2*a y 2 + x^3*a y 3) := by
  let E := wienerThin true r F - seriesMonomial (4,0)
  have he : ‖E‖ ≤ 1/128 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (wienerAxis true F) _).trans (by
      linarith [wienerThin_off_axis true r F])
  obtain ⟨V,P,hV,hP,hLow,hid⟩ := horizontal_wiener_preparation 4 E (he.trans (by norm_num))
  let a (y : ℂ) (i : Fin 4) := wienerEval (wienerRow i P) (0,y)
  refine ⟨V,a,by linarith,?_,?_,?_⟩
  · intro y hy
    apply analyticAt_pi_iff.mpr
    intro i
    exact (wienerEval_analytic (wienerRow i P) (0,y)
      (mem_ball_zero_iff.mpr (max_lt (by simp) (mem_ball_zero_iff.mp hy)))).comp
      (f := fun z : ℂ ↦ (0,z)) (by fun_prop)
  · intro y hy
    refine ⟨fun i ↦ ((wienerEval_norm _ (max_le (by simp) hy)).trans (wienerRow_le i P)).trans
      (by linarith),?_⟩
    intro i
    simpa [a] using (wienerEval_conj (wienerRow i P) 0 (conj y)).symm
  · intro x y hx hy
    have hz : ‖(x,y)‖ ≤ 1 := max_le hx hy
    let e := wienerCharacter (x,y) hz
    have hmono (k : ℕ × ℕ) : e (seriesMonomial k) = bidiskMonomial k (x,y) :=
      coefficientSeriesLift_monomial ..
    have H := congrArg e hid
    change e (wienerMul (seriesMonomial (4,0)+E) V) = e (seriesMonomial (4,0)+P) at H
    rw [show seriesMonomial (4,0)+E = wienerThin true r F by dsimp [E]; abel,
      map_add,hmono] at H
    change wienerEval (wienerMul _ _) _ = _ at H
    rw [wienerEval_mul _ _ hz] at H
    have H' := horizontal_remainder_cubic P hx hy
    rw [hLow] at H'
    simpa [e,wienerCharacter_eval,bidiskMonomial,H',a] using H


/-- Evaluation after transverse compression implements the same transverse scaling
on the complex variables, throughout the closed unit bidisk. -/
theorem horizontal_thin_eval (r : DiskCompression) (F : BidiskWiener) {x y : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    wienerEval (wienerThin true r F) (x,y) = wienerEval F (x,(r:ℂ)*y) := by
  have hm : ‖(r:ℂ)*y‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg r.property.1]
    exact (mul_le_of_le_one_right r.property.1 hy).trans r.property.2
  let e := wienerCharacter (x,y) (max_le hx hy)
  let d := wienerCharacter (x,(r:ℂ)*y) (max_le hx hm)
  have he (m : ℕ × ℕ) : e (seriesMonomial m) = bidiskMonomial m (x,y) :=
    coefficientSeriesLift_monomial ..
  have hd (m : ℕ × ℕ) : d (seriesMonomial m) = bidiskMonomial m (x,(r:ℂ)*y) :=
    coefficientSeriesLift_monomial ..
  have H : e.comp (wienerThin true r) = d := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    simp only [ContinuousLinearMap.comp_apply,wienerThin_monomial,map_smul,he,hd,
      normalDegree,ite_true,bidiskMonomial,Complex.real_smul,Complex.ofReal_pow,mul_pow]
    ring
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L F) H


theorem horizontal_wiener_unit_close (V : BidiskWiener) (hV : ‖V - seriesMonomial (0,0)‖ ≤ 1/64)
    (z : ℂ × ℂ) (hz : z ∈ ball 0 1) : ‖wienerEval V z - 1‖ ≤ 1/64 := by
  let e := wienerCharacter z (mem_ball_zero_iff.mp hz).le
  have H := (wienerEval_norm (V-seriesMonomial (0,0)) (mem_ball_zero_iff.mp hz).le).trans hV
  have hm : e (seriesMonomial (0,0)) = bidiskMonomial (0,0) z := coefficientSeriesLift_monomial ..
  change ‖e (V-seriesMonomial (0,0))‖ ≤ _ at H
  rw [map_sub,hm] at H
  simpa [bidiskMonomial,e,wienerCharacter_eval] using H


/-- The nonvanishing multiplier of the monic quartic can be removed using one
uniformly bounded real holomorphic reciprocal square root. -/
theorem horizontal_reciprocal_unit_square (V : BidiskWiener)
    (hV : ‖V - seriesMonomial (0,0)‖ ≤ 1/64) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 1) ∧ ∀ z ∈ ball (0:ℂ × ℂ) 1,
      (h z)^2 * wienerEval V z = 1 ∧ ‖h z‖^2 ≤ 2 ∧
        ((wienerEval V z).im = 0 → (h z).im = 0) := by
  have hn := horizontal_wiener_unit_close V hV
  have hp (z : ℂ × ℂ) (hz : z ∈ ball 0 1) : 0 < (wienerEval V z).re := by
    have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hn z hz))).1
    simp only [Complex.sub_re,Complex.one_re] at H
    linarith
  obtain ⟨g,ha,hs,hh,hr⟩ := analytic_sqrt_unit (wienerEval_analytic V) hp
  have hg (z : ℂ × ℂ) (hz : z ∈ ball 0 1) : g z ≠ 0 := by
    intro he
    have H := hs z hz
    rw [he,zero_pow (by decide : 2 ≠ 0)] at H
    have H' := hp z hz
    simp [← H] at H'
  refine ⟨fun z ↦ (g z)⁻¹,fun z hz ↦ (ha z hz).inv (hg z hz),fun z hz ↦ ?_⟩
  refine ⟨by rw [inv_pow,hs z hz,inv_mul_cancel₀ (by intro h; simpa [h] using hp z hz)],?_,?_⟩
  · have H := norm_sub_norm_le (1:ℂ) (wienerEval V z)
    rw [norm_one,norm_sub_rev] at H
    have hpos : 0 < ‖wienerEval V z‖ := by linarith [hn z hz]
    rw [norm_inv,inv_pow,hh z hz,inv_eq_one_div,div_le_iff₀ hpos]
    linarith [hn z hz]
  · intro h
    simp [Complex.inv_im,hr z hz h]


open scoped ComplexOrder in
/-- The multiplier of the prepared quartic is positive on the real bidisk. -/
theorem horizontal_wiener_unit_real_pos (V : BidiskWiener)
    (hV : ‖V - seriesMonomial (0,0)‖ ≤ 1/64) (x y : ℝ)
    (hz : ((x:ℂ),(y:ℂ)) ∈ ball (0:ℂ × ℂ) 1) : 0 < wienerEval V (x,y) := by
  have H := (abs_le.mp ((Complex.abs_re_le_norm _).trans (horizontal_wiener_unit_close V hV _ hz))).1
  simp only [Complex.sub_re,Complex.one_re] at H
  have R := congrArg Complex.im (wienerEval_conj V (x:ℂ) (y:ℂ))
  simp only [Complex.conj_ofReal,Complex.conj_im] at R
  exact Complex.pos_iff.mpr ⟨by linarith,by linarith⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
