import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSampleCenter
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTranslatedDepth

/-! # Transport of the physical cap and its derivative bounds to the trace center -/

noncomputable section

open Set Metric Complex Polynomial Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_standard_frame : vertexFrameLinear ![1,0] ![0,1] = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro z; funext j
  fin_cases j <;> simp [vertexFrameLinear, realSlice, smul_eq_mul]

theorem elliptic_standard_chart (x : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    vertexFrameChart x ![1,0] ![0,1] z = realSlice x + z := by
  funext j
  fin_cases j <;> simp [vertexFrameChart,realSlice,smul_eq_mul]

theorem elliptic_standard_series {f : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℝ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt f p (realSlice x)) :
    HasFPowerSeriesAt (f ∘ vertexFrameChart x ![1,0] ![0,1]) p 0 := by
  simpa only [vertexFrameSeries, elliptic_standard_frame, FormalMultilinearSeries.compContinuousLinearMap_id]
    using vertexFrameSeries_analytic hp ![1,0] ![0,1]

theorem elliptic_shift_coverage {f : (Fin 2 → ℂ) → ℂ} {x : Fin 2 → ℝ} {R r η B : ℝ} {m : ℕ}
    (hcover : R+‖x‖ ≤ r)
    (H : LocalSquareFactors (f ∘ vertexFrameChart x ![1,0] ![0,1]) r η B m) :
    LocalSquareFactors f R η B m := by
  apply H.pullback (fun z ↦ z-realSlice x)
  · intro z _; exact analyticAt_id.sub analyticAt_const
  · intro z hz
    exact (norm_sub_le ..).trans ((add_le_add hz (norm_realSlice_le x)).trans hcover)
  · intro y _
    have he : realSlice y-realSlice x = realSlice (y-x) := by
      funext i; simp [realSlice]
    refine ⟨y-x,he,?_⟩
    rw [Function.comp_apply, elliptic_standard_chart, ← he]
    congr 1; abel

theorem elliptic_moving_jet_data (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    {D T : ℝ} (hT : 0 ≤ T)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ T)
    (hjets : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D) :
    (∀ k, ‖(realBinaryRow p 5).coeff k‖ ≤ T) ∧
    ∀ k ≤ 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ D := by
  constructor
  · intro k
    by_cases hk : k<6
    · have hstd (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : ‖(![u,v] : Fin 2 → ℝ)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i; fin_cases i <;> assumption
      rw [show (realBinaryRow p 5).coeff k = _ from elliptic_standard_coeff P hx hp 5 ⟨k,hk⟩]
      exact (norm_le_pi_norm _ _).trans ((vertexRows_norm (hstd 0 1 (by norm_num) (by norm_num))
        (hstd 1 0 (by norm_num) (by norm_num)) _).trans h₅)
    · have hd : (realBinaryRow p 5).natDegree ≤ 5 := binaryRow_degree _
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 5 < k)),norm_zero]
      exact hT
  · intro k hk v hv
    have H := vertex_frame_diagonal P hx hp ![1,0] ![0,1] v k
    have hvadd : (v 0) • (![1,0] : Fin 2 → ℝ) + (v 1) • ![0,1] = v := by
      funext i; fin_cases i <;> simp
    rw [vertexFrameSeries, elliptic_standard_frame, FormalMultilinearSeries.compContinuousLinearMap_id, hvadd] at H
    let V := iteratedFDeriv ℝ k (realChartValue P.f) x
    have hn := V.le_opNorm (fun _ ↦ v)
    have hV : |V (fun _ ↦ v)| ≤ ‖V‖ := by
      simpa only [Real.norm_eq_abs] using hn.trans (mul_le_of_le_one_right (norm_nonneg _) (by
        simpa using pow_le_one₀ (norm_nonneg v) hv (n := k)))
    rw [← H, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hV
    exact ((le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast k.factorial_pos)).trans hV).trans (hjets k hk)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
