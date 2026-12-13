import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetDiskDerivatives

/-! Uniform real Taylor bounds on the entire disk used to select a restarted vertex.
The corresponding complex Taylor parent has radius proportional to the reciprocal
of the fine Taylor ratio. -/

noncomputable section

open Set Metric
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_restart_disk_parent {D : ℝ} (hD : 1 ≤ D) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ {X : ℝ}, 0 ≤ X →
      ∃ M C ε : ℝ, 0 < M ∧ 0 < C ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ}, 0 < ℓ → 0 < τ → ℓ*τ ≤ ε →
      ‖x‖ ≤ (P.L : ℝ)/2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ∃ T : TaylorParent 2, T.f = complexMicroProfile P.f x ℓ ∧
        (T.L : ℝ) = b/(ℓ*τ) ∧ T.K = K ∧ 2*(X+1) ≤ (T.L : ℝ) ∧
        (∀ y ∈ closedBall 0 X, AnalyticAt ℝ f y) ∧
        (∀ k ≤ 4, ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ k f y‖ ≤ M) ∧
        ∀ y ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 5 f y‖ ≤ C*(ℓ*τ) := by
  obtain ⟨b,K,hb,hK,Hfamily⟩ := horizontal_restart_family hD
  have hD₀ := zero_le_one.trans hD
  obtain ⟨_,_,Hdisk⟩ := target_well_derivatives hD₀ (show 0 ≤ K/b^2 by positivity)
  refine ⟨b,K,hb,hK,?_⟩
  intro X hX
  obtain ⟨M,C,hM,hC,H⟩ := Hdisk hX
  refine ⟨M,C,min 1 (b/(2*(X+1))),hM,hC,lt_min zero_lt_one (by positivity),?_⟩
  intro P x ℓ τ hℓ hτ hε hx hrad htail f hj h₅
  let s := ℓ*τ
  have hs : 0 < s := mul_pos hℓ hτ
  let L : NNReal := ⟨b/s,(div_pos hb hs).le⟩
  have hL : 0 < (L : ℝ) := div_pos hb hs
  have hX' : 0 < 2*(X+1) := by positivity
  have hlen : 2*(X+1) ≤ (L : ℝ) := (le_div_iff₀ hs).mpr
    (by rw [mul_comm _ s]; exact (le_div_iff₀ hX').mp (hε.trans (min_le_right ..)))
  have heq : (L : ℝ)*(ℓ*τ) = b := div_mul_cancel₀ _ hs.ne'
  let T : TaylorParent 2 := ⟨complexMicroProfile P.f x ℓ,L,K,hL,hK.le,
    Hfamily P x hℓ hτ hx hrad htail hj h₅ L (by linarith only [hlen,hX]) heq.le⟩
  have hf : realChartValue T.f = f := realChartValue_complexMicroProfile P.f x ℓ
  obtain ⟨p,hp⟩ := T.family.analytic 0 (mem_closedBall_self hL.le)
  have hlo (i : Fin 5) (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff p (realSlice v) i| ≤ D :=
    (directional_jet_bound T hp i v hv).trans (hf.symm ▸ hj i (by omega))
  have hfive (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff p (realSlice v) 5| ≤ D*s :=
    (directional_jet_bound T hp 5 v hv).trans (hf.symm ▸ h₅)
  have hscaled : K*(L : ℝ)^4/(L : ℝ)^6 ≤ K/b^2*s^2 := by
    change K*(b/s)^4/(b/s)^6 ≤ _
    exact le_of_eq (by field_simp)
  have hall := H hp hL (by linarith only [hlen] : X < (L : ℝ)/2) hs (hε.trans (min_le_left ..))
    hscaled (T.family.analytic.mono ball_subset_closedBall)
    (fun z hz ↦ T.family.bound z (ball_subset_closedBall hz)) (by
      filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL] with z hz
      exact (Complex.nonneg_iff.mp (T.family.nonnegative z (mem_ball_zero_iff.mp hz).le)).2.symm)
    hlo hfive
  change _ ∧ _ ∧ _ ∧ _ ∧ _ at hall
  rw [hf] at hall
  exact ⟨T,rfl,rfl,rfl,hlen,hall.2.2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
