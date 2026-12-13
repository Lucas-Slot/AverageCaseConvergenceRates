import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReferenceObjectiveControl
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalJetVolume

/-! The exact soft tilt fixes the hard plane pointwise. Freezing the physical
Taylor data on this plane therefore fixes the central hard gradient and
Hessian in the reference metric for every tested form. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem reference_hard_value {h d : ℕ} (hd : 1 ≤ 2*d) {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F G : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (hGF : G-F ∈ hardPlaneKernel p U)
    (w : Fin (1+h) → ℝ) (hw : ‖w‖ < R) :
    let m : ℝ := 2/(δ^2*a^4)
    S.referenceObjective G (0,realSlice w) = S.f (0,realSlice w)+
      (m:ℂ)*((spherePolyMin F.toMvPolynomial : ℂ)-(spherePolyMin G.toMvPolynomial : ℂ)) := by
  intro m
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let W := packFlagReal (0 : Fin 2 → ℝ) w
  have hz : realSlice W ∈ ball 0 R := mem_ball_zero_iff.mpr (by simpa [W,packFlagReal_norm] using hw)
  have he := physical_tilt_multiplier hd p (E.trans U) (0 : Fin 2 → ℝ) w
  simp only [smul_zero] at he
  have hinv := ((S.inverse (realSlice W) hz).2.2.2 _ (ball_subset_closedBall hz) he).symm
  have h₀ : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hw' : S.I (packFlagProduct h (0,realSlice w)) = realSlice W := by
    rw [←h₀,packFlagProduct_real]
    exact hinv
  have h := sampled_exact_objective_real p U E S.I m G _ W hw'
  have hF := S.physical_value 0 w
  rw [h₀] at hF
  change sampledExactObjective p U E S.I m G (0,realSlice w) = _
  rw [h,hF]
  let u := physicalBlockPoint ha.ne' hδ.ne' S.N 0 w
  have hval := physical_value_eq_on_hard_plane hGF u (physicalBlockPoint_hard ha.ne' hδ.ne' S.N w)
  change ((m*(affineProjectiveValue G (p+U u)-_) : ℝ) : ℂ) = _
  rw [hval]
  dsimp only [m,u]
  push_cast
  ring

theorem reference_hard_jets {h d : ℕ} (hd : 1 ≤ 2*d) {a δ c B R t H J M Q V r : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F G : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (hGF : G-F ∈ hardPlaneKernel p U)
    (hR : 0 < R) (ht : 0 < t) (hr : 0 < r) (hf : AnalyticOnNhd ℂ (S.referenceObjective G) (ball 0 r)) :
    fiberGradient (S.referenceObjective G) 0 = fiberGradient S.f 0 ∧ fiberHessian (S.referenceObjective G) 0 = fiberHessian S.f 0 := by
  let b := min (min R t) r
  let κ : ℂ := ((2/(δ^2*a^4) : ℝ) : ℂ)*((spherePolyMin F.toMvPolynomial : ℂ)-(spherePolyMin G.toMvPolynomial : ℂ))
  have hb : 0 < b := lt_min (lt_min hR ht) hr
  have hbR : b ≤ R := (min_le_left ..).trans (min_le_left ..)
  have hbt : b ≤ t := (min_le_left ..).trans (min_le_right ..)
  have hbr : b ≤ r := min_le_right ..
  have hm {w : Fin (1+h) → ℂ} (hw : w ∈ ball 0 b) : ((0 : Fin 2 → ℂ),w) ∈ ball 0 b := by
    simpa [mem_ball_zero_iff,Prod.norm_def] using hw
  have he := eqOn_polydisk_of_real (f := fun w ↦ S.referenceObjective G (0,w)) (g := fun w ↦ S.f (0,w)+κ) hb
    (fun w hw ↦ (hf _ (ball_subset_ball hbr (hm hw))).comp (f := fun y ↦ (0,y)) (analyticAt_const.prod analyticAt_id))
    (fun w hw ↦ ((S.physical_jets.1 _ (ball_subset_ball hbt (hm hw))).comp (f := fun y ↦ (0,y))
      (analyticAt_const.prod analyticAt_id)).add analyticAt_const)
    (fun w hw ↦ reference_hard_value hd S hGF w (hw.trans_le hbR))
  have H := hard_jets_of_slice_eq (hf _ (mem_ball_self hr)) (S.analytic_objective.add (analyticAt_const (v := κ)))
    (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hb)) (fun y hy ↦ he hy))
  have hD : fderiv ℂ (S.f + fun _ ↦ κ) = fderiv ℂ S.f := funext fun _ ↦ fderiv_add_const _
  have hpt : ((0 : Fin 2 → ℂ),(0 : Fin (1+h) → ℂ)) = 0 := rfl
  simpa only [fiberGradient,fiberHessian,hD,hpt] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
