import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParabola

/-! Local form of the stationary parabola calculation. All radii
needed to compare the jets come from analyticity of the objective
in a neighborhood of the graph point. -/

noncomputable section

open Set Metric Filter Finset
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem analytic_bounded_disk {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {g : V → E} (h : AnalyticAt ℂ g 0) :
    ∃ r : NNReal, 0 < r ∧ ∀ z ∈ closedBall 0 (r : ℝ), AnalyticAt ℂ g z ∧ ‖g z‖ ≤ ‖g 0‖+1 := by
  have he : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ g z ∧ ‖g z‖ ≤ ‖g 0‖+1 := h.eventually_analyticAt.and
    ((h.continuousAt.norm.tendsto.eventually_lt_const (by linarith : ‖g 0‖ < ‖g 0‖+1)).mono fun _ hz ↦ hz.le)
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  exact ⟨⟨r,hr.le⟩,hr,hd⟩

theorem stationary_parabola_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E → ℂ} {g : ℂ → E} {s : FormalMultilinearSeries ℂ ℂ E}
    (hs : HasFPowerSeriesAt g s 0) (hf : AnalyticAt ℂ (fun z : ℂ × E ↦ F z.1 (g z.1+z.2)) 0)
    (hstat : ∀ᶠ z in 𝓝 0, fderiv ℂ (fun u ↦ F z (g z+u)) 0=0)
    {p q : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun z ↦ F z (g z)) p 0) (hq : HasFPowerSeriesAt (fun z ↦ F z (graphParabola s z)) q 0)
    {k : ℕ} (hk : k ≤ 5) : p.coeff k=q.coeff k := by
  obtain ⟨L,hL,hg⟩ := analytic_bounded_disk hs.analyticAt
  obtain ⟨R,hR,hF⟩ := analytic_bounded_disk hf
  let B := ‖g 0‖+1
  let M := ‖F 0 (g 0)‖+1
  let A := 2*B/(L:ℝ)^3
  have hL' : 0 < (L:ℝ) := hL
  have hR' : 0 < (R:ℝ) := hR
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdr := (hp.analyticAt.eventually_analyticAt.and hq.analyticAt.eventually_analyticAt).and hstat
  obtain ⟨r,hr,Hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hdr
  let t := min (min r (L/2 : ℝ)) (min (R:ℝ) (min 1 ((R:ℝ)/(2*(A+1)))))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ := (min_le_right .. : t ≤ min (R:ℝ) (min 1 ((R:ℝ)/(2*(A+1))))).trans (min_le_right ..)
  have ht₂ : t ≤ 1 := ht₁.trans (min_le_left ..)
  have ht₃ : A*t^3 ≤ (R:ℝ)/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(A+1))).mp (ht₁.trans (min_le_right ..))
    have hpow : t^3 ≤ t := (pow_le_pow_of_le_one ht.le ht₂ (by decide : 1 ≤ 3)).trans_eq (pow_one t)
    nlinarith only [H,ht,mul_le_mul_of_nonneg_left hpow hA]
  have htr : t ≤ r := (min_le_left .. : t ≤ min r (L/2 : ℝ)).trans (min_le_left ..)
  have htR : t ≤ (R:ℝ) := (min_le_right ..).trans (min_le_left ..)
  have hb (z : ℂ) (hz : z ∈ closedBall 0 t) (u : E) (hu : u ∈ closedBall 0 (R:ℝ)) :
      AnalyticAt ℂ (fun w : E ↦ F z (g z+w)) u ∧ ‖F z (g z+u)‖ ≤ M := by
    have hw : (z,u) ∈ closedBall 0 (R:ℝ) := mem_closedBall_zero_iff.mpr
      (max_le ((mem_closedBall_zero_iff.mp hz).trans htR) (mem_closedBall_zero_iff.mp hu))
    have H := hF (z,u) hw
    refine ⟨H.1.comp (f := fun w : E ↦ (z,w)) (analyticAt_const.prod analyticAt_id),?_⟩
    simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using H.2
  exact stationary_parabola_coefficients hs hL hR (fun z hz ↦ (hg z hz).1.differentiableAt.differentiableWithinAt)
    hB hM (fun z hz ↦ (hg z hz).2) ht ((min_le_left ..).trans (min_le_right ..)) ht₃
    (fun z hz u hu ↦ (hb z hz u hu).1) (fun z hz u hu ↦ (hb z hz u hu).2)
    (fun z hz ↦ (Hr (closedBall_subset_closedBall htr hz)).2) hp hq
    (fun z hz ↦ (Hr (closedBall_subset_closedBall htr hz)).1.1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (Hr (closedBall_subset_closedBall htr hz)).1.2.differentiableAt.differentiableWithinAt) hk

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
