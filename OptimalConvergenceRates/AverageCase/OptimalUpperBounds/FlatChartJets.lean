import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltInverseOrder

/-! Composition with the inverse tilt coordinates preserves the full
directional Taylor polynomial through order four on the sampled chart. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem diagonal_zero_of_power_error {f : E → F} {p : FormalMultilinearSeries ℂ E F}
    (hp : HasFPowerSeriesAt f p 0) {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) {m k : ℕ} (hk : k < m)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ K*‖z‖^m) (v : E) :
    p k (fun _ ↦ v) = 0 := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let t := R/(2*(1+‖v‖))
  have ht : 0 < t := by dsimp [t]; positivity
  have hL (z : ℂ) : ‖L z‖ = ‖z‖*‖v‖ := norm_smul z v
  have hmap (z : ℂ) (hz : z ∈ closedBall 0 t) : L z ∈ ball 0 R := by
    rw [mem_ball_zero_iff,hL]
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*(1+‖v‖))).mp (mem_closedBall_zero_iff.mp hz)
    nlinarith only [h₁,norm_nonneg z,hR]
  have h₀ : HasFPowerSeriesAt f p (L 0) := by simpa using hp
  have h := coeff_zero_of_power_error (h₀.compContinuousLinearMap (u := L)) ht
    (mul_nonneg hK (pow_nonneg (norm_nonneg v) m))
    (fun z hz ↦ ((hf _ (hmap z hz)).comp (L.analyticAt _)).differentiableAt.differentiableWithinAt) m
    (fun z hz ↦ (hb _ (hmap z hz)).trans_eq (by rw [hL,mul_pow]; ring)) hk
  change p k (fun _ ↦ (1 : ℂ) • v)=0 at h
  simpa using h

theorem flat_chart_taylor_jets [CompleteSpace E] {I : E → E} {f : E → F} {R S C M : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hC : 0 ≤ C) {m : ℕ}
    (hI : AnalyticOnNhd ℂ I (ball 0 R))
    (hIb : ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^m)
    (hf : AnalyticOnNhd ℂ f (ball 0 S)) (hb : ∀ z ∈ ball 0 S, ‖f z‖ ≤ M)
    {p q : FormalMultilinearSeries ℂ E F} (hp : HasFPowerSeriesAt (f ∘ I) p 0)
    (hq : HasFPowerSeriesAt f q 0) {k : ℕ} (hk : k < m) (v : E) :
    p k (fun _ ↦ v)=q k (fun _ ↦ v) := by
  let T := min R (S/32)
  have hT : 0 < T := lt_min hR (by positivity)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self hS))
  have hmap (z : E) (hz : z ∈ ball 0 T) :
      z ∈ ball 0 R ∧ z ∈ ball 0 (S-S/2) ∧ I z ∈ ball 0 (S-S/2) := by
    have hz' := mem_ball_zero_iff.mp hz
    have hr := ball_subset_ball (min_le_left .. : T ≤ R) hz
    have hs := hz'.trans_le (min_le_right .. : T ≤ S/32)
    exact ⟨hr,mem_ball_zero_iff.mpr (by linarith),mem_ball_zero_iff.mpr (by linarith only [(hIb z hr).1,hs,hS])⟩
  let K := (2*M/(S/2))*C
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H := diagonal_zero_of_power_error (hp.sub hq) hT hK hk (fun z hz ↦ by
    obtain ⟨hr,hs,hs'⟩ := hmap z hz
    exact ((hf _ (ball_subset_ball (by linarith : S-S/2 ≤ S) hs')).comp (hI _ hr)).sub
      (hf _ (ball_subset_ball (by linarith : S-S/2 ≤ S) hs))) (fun z hz ↦ by
    obtain ⟨hr,hs,hs'⟩ := hmap z hz
    have H' := chart_variation (by positivity : 0 < S/2) hf hb hs hs'
    apply H'.trans
    exact (mul_le_mul_of_nonneg_left (hIb z hr).2 (by positivity)).trans_eq (by dsimp only [K]; ring)) v
  exact sub_eq_zero.mp H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
