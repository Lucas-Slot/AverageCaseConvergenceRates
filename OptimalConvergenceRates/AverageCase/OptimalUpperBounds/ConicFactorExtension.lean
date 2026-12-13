import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicNormalCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaSquares

/-! Extension of two real disk factors from the stationary conic to three
holomorphic squares on a fixed bidisk. The hypotheses on the conic use
only the values of the horizontal and vertical pieces. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem conic_factor_extension (E A B N M : BidiskWiener) {a : ℝ} (ha₀ : a ≠ 0)
    (ha : |a| ≤ 1/2)
    (hsmall : ‖E‖ + (‖A‖ + (2+|a|⁻¹)*‖N‖)^2 + (‖B‖ + (2+|a|⁻¹)*‖M‖)^2 ≤ 1/8)
    (htrace : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
      wienerEval E (x,y) = (wienerEval A (x/2,0)+wienerEval N (0,y/2))^2+
        (wienerEval B (x/2,0)+wienerEval M (0,y/2))^2)
    (hstat : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
      HasDerivAt (fun v ↦ wienerEval E (x,v)) 0 y) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ (z 0*z 1+(a:ℂ))^2+wienerEval E (z 0,z 1)) (1/2) 0 4 3 := by
  obtain ⟨U,hU,hu⟩ := conic_normal_correction A N ha₀
  obtain ⟨V,hV,hv⟩ := conic_normal_correction B M ha₀
  let R := E-wienerMul U U-wienerMul V V
  have hU₂ := pow_le_pow_left₀ (norm_nonneg U) hU 2
  have hV₂ := pow_le_pow_left₀ (norm_nonneg V) hV 2
  have hR : ‖R‖ ≤ 1/8 := by
    have H₀ := norm_sub_le E (wienerMul U U)
    have H₁ := norm_sub_le (E-wienerMul U U) (wienerMul V V)
    dsimp only [R]
    nlinarith only [H₀,H₁,wienerMul_bound U U,wienerMul_bound V V,hU₂,hV₂,hsmall]
  have hev {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      wienerEval R (x,y) = wienerEval E (x,y)-wienerEval U (x,y)^2-wienerEval V (x,y)^2 := by
    let z := (x,y)
    have hz : ‖z‖ ≤ 1 := max_le hx hy
    change wienerCharacter z hz (E-wienerMul U U-wienerMul V V) = _
    rw [map_sub,map_sub,wienerCharacter_eval,wienerCharacter_eval,wienerCharacter_eval,
      wienerEval_mul _ _ hz,wienerEval_mul _ _ hz]
    dsimp only [z]
    ring
  have hcond (x : ℂ) (hl : |a| < ‖x‖) : ‖-(a:ℂ)/x‖ < 1 ∧ x*(-(a:ℂ)/x) = -(a:ℂ) := by
    have hp := (abs_nonneg a).trans_lt hl
    constructor
    · simpa [norm_div,div_lt_one hp] using hl
    · field_simp [norm_pos_iff.mp hp]
  have hz (x : ℂ) (hl : |a| < ‖x‖) (hx : ‖x‖ < 1) : wienerEval R (x,-(a:ℂ)/x) = 0 := by
    obtain ⟨hy,hxy⟩ := hcond x hl
    rw [hev hx.le hy.le,htrace _ _ hx hy hxy,(hu _ _ hx hy hxy).1,(hv _ _ hx hy hxy).1]
    ring
  have hd (x : ℂ) (hl : |a| < ‖x‖) (hx : ‖x‖ < 1) :
      deriv (fun v ↦ wienerEval R (x,v)) (-(a:ℂ)/x) = 0 := by
    let y := -(a:ℂ)/x
    obtain ⟨hy,hxy⟩ := hcond x hl
    have h := ((hstat x y hx hy hxy).sub ((hu x y hx hy hxy).2.pow 2)).sub ((hv x y hx hy hxy).2.pow 2)
    have he : (fun v ↦ wienerEval R (x,v)) =ᶠ[𝓝 y] fun v ↦
        wienerEval E (x,v)-wienerEval U (x,v)^2-wienerEval V (x,v)^2 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with v hv using hev hx.le hv.le
    simpa using (h.congr_of_eventuallyEq he).deriv
  obtain ⟨g,hg,hid⟩ := hyperbola_square_factors R U V ha₀ ha hR hz hd
  refine ⟨g,fun i z hh ↦ ⟨(hg i z hh).1,(hg i z hh).2.trans ?_⟩,?_⟩
  · apply max_le le_rfl (max_le _ _)
    · nlinarith only [hU₂,hsmall,norm_nonneg E,sq_nonneg (‖B‖+(2+|a|⁻¹)*‖M‖)]
    · nlinarith only [hV₂,hsmall,norm_nonneg E,sq_nonneg (‖A‖+(2+|a|⁻¹)*‖N‖)]
  intro x hx
  obtain ⟨hr,hh⟩ := hid x hx
  refine ⟨hr,?_⟩
  let z := realSlice x
  have hn (i : Fin 2) : ‖z i‖ ≤ 1 := ((norm_le_pi_norm z i).trans ((norm_realSlice_le x).trans hx)).trans (by norm_num)
  rw [←hh]
  change (z 0*z 1+(a:ℂ))^2+wienerEval E (z 0,z 1)+_ =
    wienerEval U (z 0,z 1)^2+wienerEval V (z 0,z 1)^2+((z 0*z 1+(a:ℂ))^2+wienerEval R (z 0,z 1))+_
  rw [hev (hn 0) (hn 1)]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
