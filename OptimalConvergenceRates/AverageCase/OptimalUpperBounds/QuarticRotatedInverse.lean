import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedTilt
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltInverseOrder

/-! Uniform conjugacy of the actual exact inverse under the five initial rotations. -/

noncomputable section

open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def rotatedQuarticInverse {h : ℕ} (T : ChartFrame 2) (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) :=
  fun z ↦ expandedFlagMap h T (I (contractedFlagMap h T z))

theorem quartic_rotated_inverse (h : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ ∀ {d : ℕ}, 2 ≤ d → ∀ {R : ℝ}, 0 < R →
    ∀ (i : Fin 5) (p : Fin (3+h) → ℝ) (U U' : ChartFrame (3+h))
      (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)),
      (∀ j k, |U' (Pi.single k 1) j| ≤ K) →
      complexFrame U' = (complexFrame U).comp (contractedFlagMap h (quarticTestRotation i)) →
      ExactFlagInverse d p U R I → AnalyticOnNhd ℂ I (ball 0 R) →
      let I' := rotatedQuarticInverse (quarticTestRotation i) I
      ExactFlagInverse d p U' (min R R₀) I' ∧ AnalyticOnNhd ℂ I' (ball 0 (min R R₀)) ∧
        ∀ z ∈ ball 0 (min R R₀), ‖I' z-z‖ ≤ C*‖z‖^5 := by
  obtain ⟨S, C, hS, hC, HC⟩ := exact_soft_chart_inverse_order_five_unique (3+h) hK
  refine ⟨S/64, C, by positivity, hC, ?_⟩
  intro d hd R hR i p U U' I hU' hV hI hIa I'
  let T := quarticTestRotation i
  let L := contractedFlagMap h T
  let L' := expandedFlagMap h T
  let slots := univ.map (softFlagEmbedding h)
  let r := min R (S/64)
  have hrR : r ≤ R := min_le_left ..
  have hrS : r ≤ S / 64 := min_le_right ..
  have hrS' : r ≤ S := hrS.trans (by linarith)
  have hL (z : Fin (3+h) → ℂ) : ‖L z‖ ≤ ‖z‖ := (contractedFlagMap_bounds i z).1
  have hL' (z : Fin (3+h) → ℂ) : ‖L' z‖ ≤ 4*‖z‖ := (contractedFlagMap_bounds i z).2
  have hLz (z : Fin (3+h) → ℂ) (hz : z ∈ ball 0 r) : L z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr ((hL z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hrR))
  obtain ⟨J, hJ⟩ := HC d hd slots p U' hU'
  have he (z : Fin (3+h) → ℂ) (hz : z ∈ ball 0 r) : I' z = J z := by
    have hz' : z ∈ ball 0 S := ball_subset_ball hrS' hz
    obtain ⟨hIz, hEq, _⟩ := hI (L z) (hLz z hz)
    have hCand : ‖I' z‖ ≤ 32*‖z‖ :=
      (hL' (I (L z))).trans (by linarith only [hIz, hL z])
    apply (hJ z hz').2.2.2.2.2.2 (I' z) (mem_closedBall_zero_iff.mpr
      (hCand.trans (by linarith only [(mem_ball_zero_iff.mp hz).le, hrS, hS.le])))
    apply (show Function.Injective L from fun x y hxy ↦ by
      simpa only [L, L', expanded_contractedFlagMap] using congrArg L' hxy)
    rw [map_add, show L (I' z) = I (L z) from contracted_expandedFlagMap ..]
    rw [hV, show L (tiltError d slots p ((complexFrame U).comp L) (I' z)) = _ from
      contractedFlagMap_tilt T d p (complexFrame U) (I' z), show L (I' z) = I (L z) from contracted_expandedFlagMap ..]
    exact hEq
  constructor
  · intro z hz
    have H := hJ z (ball_subset_ball hrS' hz)
    rw [he z hz]
    exact ⟨H.1, H.2.2.1, H.2.2.2.2.2.1, fun v hv hv' ↦
      H.2.2.2.2.2.2 v (closedBall_subset_closedBall hrS' hv) hv'⟩
  constructor
  · intro z hz
    exact (L'.analyticAt _).comp ((hIa _ (hLz z hz)).comp (L.analyticAt _))
  · intro z hz
    rw [he z hz]
    exact (hJ z (ball_subset_ball hrS' hz)).2.1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
