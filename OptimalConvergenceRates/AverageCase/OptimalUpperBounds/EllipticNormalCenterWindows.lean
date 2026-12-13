import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMovingNormalCenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNearbyCenterWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MicroTaylorCoordinates

/-! The measured rows on a fine center grid inherit the true center's strict
harmonic widths. The sample determines the center and the coordinates, while
the Gaussian window uses the same reconstruction map for every sample. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticNormalCoordinates (g : (Fin 5 → ℝ) → Fin 5 → ℝ) (f : (Fin 2 → ℝ) → ℝ)
    (z : Fin 2 → ℝ) : Fin 12 → ℝ :=
  let r := ellipticMeasuredRows f z
  ellipticDecodeRows (g (ellipticRawQuartic r)) r

theorem EllipticNormalCenter.trace_zero {g P θ f x} (H : EllipticNormalCenter g P θ f x) :
    ellipticNormalCoordinates g f x 7 = 0 ∧ ellipticNormalCoordinates g f x 8 = 0 := by
  have hn := H.center_norm
  have hx : x ∈ closedBall (0 : Fin 2 → ℝ) P := mem_closedBall_zero_iff.mpr (by linarith only [hn,norm_nonneg x])
  have ht := (H.frame x hx).2.2.2.2
  change |ellipticNormalCoordinates g f x 7| ≤ _ ∧ |ellipticNormalCoordinates g f x 8| ≤ _ at ht
  simpa only [sub_self,norm_zero,mul_zero,abs_nonpos_iff] using ht

theorem EllipticNormalCenter.nearby_window {g P θ f x} (H : EllipticNormalCenter g P θ f x)
    (hP : 0 < P) (hf : AnalyticAt ℝ f x) {D K w₄ w₃ w₂ a : ℝ} (hK : 2 ≤ K)
    (hb : ‖ellipticNormalCoordinates g f x‖ < D)
    (hwidth : ∀ i : Fin 12, i ≠ 7 → i ≠ 8 →
      |ellipticNormalCoordinates g f x i| < ellipticNonlinearWidths D w₄ w₃ 0 w₂ a i) :
    ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      ellipticMeasuredRows f z ∈ ellipticRadialWindow (EllipticCubicFrame.normal (D:=D)) w₄ w₃ (K*Δ) w₂ a := by
  have hx : x ∈ ball (0 : Fin 2 → ℝ) P := mem_ball_zero_iff.mpr
    (H.center_norm.trans_lt (by linarith))
  have hd : ∀ᶠ z in 𝓝 x, z ∈ closedBall (0 : Fin 2 → ℝ) P :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hc : ContinuousAt (ellipticNormalCoordinates g f) x :=
    ((H.frame x (ball_subset_closedBall hx)).2.2.2.1.continuousAt).comp (ellipticMeasuredRows_continuousAt hf)
  apply elliptic_nearby_radial_window (.normal (D:=D)) (by linarith) hc hb _ _ hwidth
  · exact hd.mono fun z hz ↦ (H.frame z hz).2.2.1
  · filter_upwards [hd] with z hz
    have h := (H.frame z hz).2.2.2.2
    have hK' := mul_le_mul_of_nonneg_right hK (norm_nonneg (z-x))
    exact ⟨h.1.trans hK',h.2.trans hK'⟩

theorem elliptic_measured_micro_recenter (f : (Fin 2 → ℝ) → ℝ) (x₀ z : Fin 2 → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ellipticMeasuredRows (microProfile f (x₀+ℓ • z) ℓ) 0 = ellipticMeasuredRows (microProfile f x₀ ℓ) z := by
  apply binaryOutputEquiv.injective
  change binaryOutputEquiv (fun j ↦ binaryTaylorRow j (microProfile f _ ℓ) 0) =
    binaryOutputEquiv (fun j ↦ binaryTaylorRow j (microProfile f _ ℓ) z)
  simp only [micro_taylor_blocks _ _ _ hℓ,smul_zero,add_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
