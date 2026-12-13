import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPhysicalChartGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlotUnit

/-! # A common physical complex disk at all sampled flags

The physical rational objective agrees with the sampled analytic objective throughout
a disk chosen before the form, center, hard normalization and preceding radius.
The same disk stays uniformly away from the complex projective denominator's zeros. -/

noncomputable section

open Set Metric Complex Finset Filter
open scoped Topology
open OptimalConvergenceRates.QuarticConvergence OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_frame_disk (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ (T : ChartFrame n), (∀ i j, |T (Pi.single j 1) i| ≤ K) →
      ∀ (p : Fin n → ℝ) (z : Fin n → ℂ), ‖z‖ ≤ r →
        1 / 2 ≤ ‖chartDenominator (realSlice p + complexFrame T z)‖ := by
  let L := (n : ℝ) * K
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hK
  have hc : Continuous (fun t : ℝ ↦ (n : ℝ) * (L * t) ^ 2) := by fun_prop
  have hnear := hc.continuousAt (x := 0) |>.eventually_lt_const
    (show (n : ℝ) * (L * 0) ^ 2 < 1 / 2 by norm_num)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro T hT p z hz
  have hq := H (y := ‖z‖) (by
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hz.trans_lt (half_lt_self hε))
  let v := complexFrame T z
  have hv : ‖v‖ ≤ L * ‖z‖ := complexFrame_bound T hT hK z
  apply chartDenominator_norm_lower
  simp only [Pi.add_apply, Complex.add_im, realSlice, ofReal_im, zero_add]
  calc ∑ i, (v i).im ^ 2 ≤ ∑ _i : Fin n, (L * ‖z‖) ^ 2 := by
         apply sum_le_sum
         intro i _
         rw [← sq_abs]
         exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
           ((norm_le_pi_norm v i).trans hv)) 2
       _ = (n : ℝ) * (L * ‖z‖) ^ 2 := by simp
       _ ≤ 1 / 2 := hq.le

theorem sampled_observation_disk (h : ℕ) {δ c Z t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ r < t ∧ ∀ {d : ℕ} {a B R H J M Q V : ℝ} {ha : 0 < a}
      {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      a ≤ 1 → ‖frameParameters p U‖ ≤ Z →
      let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
      let v (z) := realSlice p + complexFrame (E.trans U) (packFlagProduct h z)
      let f (z) := ((2 / (δ ^ 2 * a ^ 4) : ℝ) : ℂ) * centeredChart F (v z)
      (∀ i j, |(E.trans U) (Pi.single j 1) i| ≤ K) ∧
        (∀ z ∈ closedBall 0 r, 1 / 2 ≤ ‖chartDenominator (v z)‖) ∧
        AnalyticOnNhd ℂ f (closedBall 0 r) ∧ EqOn S.f f (closedBall 0 r) ∧
        ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ M := by
  let D := max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹
  let L := ((3 + h : ℕ) : ℝ) * max 1 Z
  let K := L * (δ * (4 * D))
  have hD : 1 ≤ D := le_max_left ..
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hZ : 0 < max 1 Z := zero_lt_one.trans_le (le_max_left ..)
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨s, hs, hden⟩ := physical_frame_disk (3 + h) hK.le
  let b := min t s
  have hb : 0 < b := lt_min ht hs
  have hhalf := half_lt_self hb
  refine ⟨K, b / 2, hK, half_pos hb, hhalf.trans_le (min_le_left ..), ?_⟩
  intro d a B R H J M Q V ha p U F P S ha₁ hp E v f
  have hU (i k) : |U (Pi.single k 1) i| ≤ max 1 Z := (norm_le_pi_norm _ k).trans
    ((norm_le_pi_norm _ i).trans (((le_max_right ..).trans (le_max_left ..) :
      ‖fun i j ↦ U (Pi.single j 1) i‖ ≤ ‖frameParameters p U‖).trans (hp.trans (le_max_right ..))))
  have hentry (i k) : |(E.trans U) (Pi.single k 1) i| ≤ K := by
    let x := E (Pi.single k 1)
    have hx := coordinateFlagFrame_bound _ (sampledBlockFrame_bound ha hδ hD S.N S.hard_bound)
      (Pi.single k (1 : ℝ))
    rw [Pi.norm_single, norm_one, mul_one] at hx
    have h₀ : ‖x‖ ≤ δ * (4 * D) := hx.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) ha₁) hδ.le)
    have hy := complexFrame_bound U hU hZ.le (realSlice x)
    rw [complexFrame_real, norm_realSlice_eq, norm_realSlice_eq] at hy
    exact (norm_le_pi_norm (U x) i).trans (hy.trans (mul_le_mul_of_nonneg_left h₀ hL.le))
  have hdisk {z} (hz : ‖z‖ ≤ b) : 1 / 2 ≤ ‖chartDenominator (v z)‖ :=
    hden _ hentry p _ ((norm_packFlagProduct z).le.trans (hz.trans (min_le_right ..)))
  have ha' : AnalyticOnNhd ℂ f (ball 0 b) := by
    intro z hz
    have hn := hdisk (mem_ball_zero_iff.mp hz).le
    have hne : chartDenominator (v z) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hn)
    exact analyticAt_const.mul ((analyticAt_centeredChart F hne).comp
      (analyticAt_const.add (((complexFrame (E.trans U)).analyticAt _).comp
        (f := packFlagProduct h) ((packFlagProduct h).analyticAt z))))
  have he : S.f =ᶠ[𝓝 0] f := by
    simpa only [f, v, E, complexFrame_trans_apply, physicalBlockMap, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using sampled_physical_chart_germ S
  have hsub := ball_subset_ball (x := (0 : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ))) (min_le_left t s)
  have heq := (S.physical_jets.1.mono hsub).eqOn_of_preconnected_of_eventuallyEq ha'
    (convex_ball (0 : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ)) b).isPreconnected (mem_ball_self hb) he
  have hclosed := closedBall_subset_ball (x := (0 : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ))) hhalf
  refine ⟨hentry, fun z hz ↦ hdisk ((mem_closedBall_zero_iff.mp hz).trans hhalf.le),
    ha'.mono hclosed, heq.mono hclosed, ?_⟩
  intro z hz
  rw [← heq (hclosed hz)]
  exact S.physical_jets.2.1 _ (hsub (hclosed hz))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
