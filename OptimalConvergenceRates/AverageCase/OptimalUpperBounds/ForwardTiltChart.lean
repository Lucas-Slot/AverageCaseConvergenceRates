import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenTiltValues

/-! The forward change to exact tilt coordinates maps a uniform small
ball back into the domain of the fixed inverse. It fixes every hard slot. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem forward_tilt_chart {n : ℕ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ t : ℝ, 0 < t ∧ ∀ {d : ℕ}, 1 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ) (U : ChartFrame n),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      ∀ I : (Fin n → ℂ) → (Fin n → ℂ),
        (∀ y ∈ ball 0 R, ∀ z ∈ closedBall 0 R, z + tiltError d s x (complexFrame U) z = y → z = I y) →
        let F (z : Fin n → ℂ) := z + tiltError d s x (complexFrame U) z
        ∀ z ∈ ball 0 t, AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 2*‖z‖ ∧ F z ∈ ball 0 R ∧ I (F z) = z ∧
          (∀ i ∉ s, F z i = z i) ∧ ((∀ i, (z i).im = 0) → ∀ i, (F z i).im = 0) := by
  obtain ⟨ρ,M,hρ,hM,H⟩ := physical_tilt_error_bounds n (show 0 ≤ (n : ℝ)*K by positivity)
  let t := min ρ (min (R/2) (1/(M+1)))
  have ht : 0 < t := lt_min hρ (lt_min (by positivity) (by positivity))
  refine ⟨t,ht,?_⟩
  intro d hd s x U hU I hI F z hz
  obtain ⟨ha,hb⟩ := H d hd s x (complexFrame U) (complexFrame_bound U hU hK)
  have hzρ := ball_subset_ball (min_le_left .. : t ≤ ρ) hz
  have hz' := mem_ball_zero_iff.mp hz
  have hzR := hz'.trans_le ((min_le_right ..).trans (min_le_left ..) : t ≤ R/2)
  have hzM := hz'.le.trans ((min_le_right ..).trans (min_le_right ..) : t ≤ 1/(M+1))
  have hM' := (le_div_iff₀ (by positivity : 0 < M+1)).mp hzM
  have hm : M*‖z‖ ≤ 1 := by linarith only [hM',norm_nonneg z]
  have hF : ‖F z‖ ≤ 2*‖z‖ := by
    have hh := (norm_add_le z _).trans (add_le_add le_rfl (hb z hzρ))
    change ‖z+tiltError d s x (complexFrame U) z‖ ≤ _
    nlinarith only [hh,mul_le_mul_of_nonneg_right hm (norm_nonneg z)]
  have hmem : F z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith only [hF,hzR])
  refine ⟨analyticAt_id.add (ha z hzρ),hF,hmem,(hI _ hmem z (mem_closedBall_zero_iff.mpr (by linarith)) rfl).symm,
    fun i hi ↦ by simp [F,tiltError,hi],?_⟩
  intro hr i
  let v (j : Fin n) := (z j).re
  have he : z = realSlice v := by
    ext1 j
    exact Complex.ext rfl (hr j)
  rw [he]
  have hh := tiltError_real_coordinates (by omega : 1 ≤ 2*d) s x U v i
  change (realSlice v i + tiltError d s x (complexFrame U) (realSlice v) i).im = 0
  change (realSlice v + tiltError d s x (complexFrame U) (realSlice v)) i = _ at hh
  rw [show realSlice v i + tiltError d s x (complexFrame U) (realSlice v) i = _ from hh]
  split <;> rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
