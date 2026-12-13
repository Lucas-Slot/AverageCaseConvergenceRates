import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReciprocalMean

/-! Averaging the real-well heights in the unused Hessian coefficient.
The offset can be any frozen cubic and quartic row. The explicit estimate
is uniform in that offset and loses a single logarithm. -/

noncomputable section

open Set Metric MeasureTheory
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_minimum_pointwise (c : ℕ → ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) {x y : ℝ}
    (hx : |x| ≤ R) (hy : |y| ≤ R) :
    vertexTransverseMinimum c R ≤ vertexTransverseQuadratic c x y := by
  obtain ⟨_,_,_,hle⟩ := vertex_transverse_minimum_attained c hR
  apply hle ![x,y]
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i; fin_cases i
  · exact hx
  · exact hy

theorem transverse_hessian_majorant {v h τ J K H : ℝ} (hτ : 0 < τ) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hvoid : v < -J*τ → h=0) (hnear : h ≤ K*τ^2)
    (hfar : (J+1)*τ ≤ v → h ≤ H*τ^3/v) :
    h ≤ (K*(J+1)+H)*τ^2*(τ*(max τ |v|)⁻¹) := by
  have hc : 0 ≤ K*(J+1)+H := by positivity
  have hm : 0 < max τ |v| := hτ.trans_le (le_max_left ..)
  have hscale : (K*(J+1)+H)*τ^2*(τ*(max τ |v|)⁻¹)=(K*(J+1)+H)*τ^3/(max τ |v|) := by ring
  rw [hscale,le_div_iff₀ hm]
  by_cases hv : v < -J*τ
  · rw [hvoid hv,zero_mul]; positivity
  by_cases hf : (J+1)*τ ≤ v
  · have hv : τ ≤ v := (le_mul_of_one_le_left hτ.le (le_add_of_nonneg_left hJ)).trans hf
    rw [abs_of_pos (hτ.trans_le hv),max_eq_right hv]
    apply ((le_div_iff₀ (hτ.trans_le hv)).mp (hfar hf)).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hab : |v| ≤ (J+1)*τ := abs_le.mpr ⟨by linarith only [le_of_not_gt hv,hτ],le_of_not_ge hf⟩
  have hmax := max_le (le_mul_of_one_le_left hτ.le (le_add_of_nonneg_left hJ)) hab
  calc h*max τ |v| ≤ (K*τ^2)*((J+1)*τ) := mul_le_mul hnear hmax hm.le (by positivity)
       _ ≤ _ := by nlinarith only [mul_nonneg hH (show 0 ≤ τ^3 by positivity)]

theorem transverse_hessian_mean {r M τ J K H : ℝ} (a : Fin 5 → ℝ) (hM : 0 ≤ M) (hτ : 0 < τ)
    (hτ₁ : τ ≤ 1) (hJ : 0 ≤ J) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (h : ℝ → ℝ) (hi : IntegrableOn h (Icc (-M) M))
    (hvoid : ∀ u ∈ Icc (-M) M, u+vertexTransverseOffset r a < -J*τ → h u=0)
    (hnear : ∀ u ∈ Icc (-M) M, h u ≤ K*τ^2)
    (hfar : ∀ u ∈ Icc (-M) M, (J+1)*τ ≤ u+vertexTransverseOffset r a →
      h u ≤ H*τ^3/(u+vertexTransverseOffset r a)) :
    (∫ u in Icc (-M) M, h u) ≤ (K*(J+1)+H)*τ^3*(2*M+2*Real.log τ⁻¹) := by
  let s := Icc (-M) M
  let q := vertexTransverseOffset r a
  let A := (K*(J+1)+H)*τ^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let g (u : ℝ) := τ*(max τ |u+q|)⁻¹
  have hcont : Continuous g := by
    exact continuous_const.mul ((continuous_const.max (continuous_id.add continuous_const).abs).inv₀
      (fun u ↦ (hτ.trans_le (le_max_left τ |u+q|)).ne'))
  have hg : IntegrableOn g s := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have HM := affine_strip_mean hτ hτ₁ hM (-q)
  simp only [sub_neg_eq_add] at HM
  change (∫ u in s, g u) ≤ τ*(2*M+2*Real.log τ⁻¹) at HM
  calc
    _ ≤ ∫ u in s, A*g u := by
      apply setIntegral_mono_on hi (hg.const_mul A) measurableSet_Icc
      intro u hu
      exact transverse_hessian_majorant hτ hJ hK hH (hvoid u hu) (hnear u hu) (hfar u hu)
    _ = A*∫ u in s, g u := integral_const_mul ..
    _ ≤ A*(τ*(2*M+2*Real.log τ⁻¹)) := mul_le_mul_of_nonneg_left HM hA
    _ = _ := by dsimp only [A]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
