import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientSeries
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiation along a moving Wiener series and a moving bidisk point.
The bound on the evaluation character makes convergence in the coefficients
uniform throughout the open bidisk. -/

noncomputable section
open Set Metric Filter Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem tendsto_wienerEval {ι : Type*} {L : Filter ι} {F : ι → BidiskWiener} {A : BidiskWiener}
    {y : ι → ℂ × ℂ} {z : ℂ × ℂ} (hF : Tendsto F L (𝓝 A)) (hy : Tendsto y L (𝓝 z))
    (hz : ‖z‖ < 1) : Tendsto (fun u ↦ wienerEval (F u) (y u)) L (𝓝 (wienerEval A z)) := by
  have hn := hy (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have h₀ : Tendsto (fun u ↦ wienerEval (F u-A) (y u)) L (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using (hF.sub_const A).norm)
    filter_upwards [hn] with u hu
    exact wienerEval_norm _ (mem_ball_zero_iff.mp hu).le
  have h₁ := ((wienerEval_analytic A _ (mem_ball_zero_iff.mpr hz)).continuousAt.tendsto.comp hy)
  apply (zero_add (wienerEval A z) ▸ h₀.add h₁).congr'
  filter_upwards [hn] with u hu
  let e := wienerCharacter (y u) (mem_ball_zero_iff.mp hu).le
  change e (F u-A)+e A = e (F u)
  rw [map_sub,sub_add_cancel]

theorem wiener_moving_path {I : Set ℝ} {t : ℝ} {P : ℝ → BidiskWiener} {D : BidiskWiener}
    {y : ℝ → ℂ × ℂ} {v : ℂ × ℂ} (hP : HasDerivWithinAt P D I t)
    (hy : HasDerivWithinAt y v I t) (hn : ‖y t‖ < 1) (g : WienerPair)
    (hg : HasWienerGradient (wienerEval (P t)) g) :
    HasDerivWithinAt (fun u ↦ wienerEval (P u) (y u))
      (wienerEval D (y t)+wienerDot g (y t) v) I t := by
  let L := 𝓝[I \ {t}] t
  have hy' : Tendsto y L (𝓝 (y t)) :=
    hy.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  have hc := tendsto_wienerEval (hasDerivWithinAt_iff_tendsto_slope.mp hP) hy' hn
  have hv := hasDerivWithinAt_iff_tendsto_slope.mp (hg.path hy hn)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr ((hc.add hv).congr' ?_)
  filter_upwards [hy' (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hn))] with u hu
  let e := wienerCharacter (y u) (mem_ball_zero_iff.mp hu).le
  simp only [slope_def_module]
  change e ((u-t)⁻¹ • (P u-P t)) + (u-t)⁻¹ • (e (P t)-wienerEval (P t) (y t)) =
    (u-t)⁻¹ • (e (P u)-wienerEval (P t) (y t))
  rw [map_smul,map_sub,← smul_add,sub_add_sub_cancel]

theorem HasWienerGradient.add_series {F G : BidiskWiener} {U V : WienerPair}
    (hu : HasWienerGradient (wienerEval F) U) (hv : HasWienerGradient (wienerEval G) V) :
    HasWienerGradient (wienerEval (F+G)) (U+V) := by
  intro z hz
  have he (f g : BidiskWiener) (x : ℂ × ℂ) (hx : ‖x‖ ≤ 1) :
      wienerEval (f+g) x = wienerEval f x+wienerEval g x := (wienerCharacter x hx).map_add _ _
  have hh := (hu z hz).add (hv z hz)
  apply HasFDerivAt.congr_of_eventuallyEq _ (by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx using
      he F G x (mem_ball_zero_iff.mp hx).le)
  convert! hh using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [he _ _ z hz.le,add_mul]
  ring

theorem HasWienerGradient.smul_series {F : BidiskWiener} {U : WienerPair}
    (h : HasWienerGradient (wienerEval F) U) (c : ℝ) :
    HasWienerGradient (wienerEval (c • F)) (c • U) := by
  intro z hz
  have he (f : BidiskWiener) (x : ℂ × ℂ) (hx : ‖x‖ ≤ 1) :
      wienerEval (c • f) x = (c : ℂ)*wienerEval f x := (wienerCharacter x hx).map_smul _ _
  apply HasFDerivAt.congr_of_eventuallyEq _ (by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx using
      he F x (mem_ball_zero_iff.mp hx).le)
  convert (h z hz).const_mul (c : ℂ) using 1
  simp [he _ z hz.le,smul_add,smul_smul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
