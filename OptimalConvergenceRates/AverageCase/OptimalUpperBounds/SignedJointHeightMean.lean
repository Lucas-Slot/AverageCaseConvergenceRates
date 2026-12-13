import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedJointProbability

/-! Weighted domination of the measured Taylor outputs by Lebesgue
measure. The actual residual may use a different parent or section at
each height level. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def signedJointDensity (D δ r j A L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal D * (ENNReal.ofReal ((2^12*δ^14)⁻¹*r^10*A^12*j^19)*2) *
    ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4)

theorem signed_joint_density_finite (D δ r j A L : ℝ) : signedJointDensity D δ r j A L ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) ENNReal.ofReal_ne_top

theorem signed_joint_height_mean (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hP : 0 ≤ P₀) (L₀ : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L₀ →
      let f := softFlagEmbedding h
      let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      let Z (F : Form ((3+h)+1) (2*d)) := splitTiltJet i (projectiveTaylorBlock le_rfl p U F)
      ∀ (x q y : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ‖q+L • y‖ ≤ P₀ →
      ∀ (b : TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ) → ℝ≥0∞)
        (w : SignedJointOutput h hd → ℝ≥0∞), Measurable b → Measurable w →
      (∀ z, b z ≠ 0 → SignedJointSection hd p U l hr hδ hj c B R t H J M Q V A e L x q y {v | b z ≤ w v} z) →
      (∫⁻ F, b (Z F) ∂law ((3+h)+1) (2*d)) ≤ signedJointDensity D δ r j A L * ∫⁻ v, w v := by
  obtain ⟨η,D,hη,hD,Hj⟩ := signed_joint_probability (c := c) (B := B) (Q := Q) (V := V)
    h d hd hδ hR ht hH hJ hM hP L₀
  refine ⟨η,D,hη,hD,?_⟩
  intro l r j A L hl hr hj hA hL e hσ hscale p U hp f i Z x q y hx hy b w hb hw hh
  have hZ : Measurable Z := by
    change Measurable (fun F ↦ splitTiltJet i (projectiveTaylorBlock le_rfl p U F))
    simp_rw [←fullTaylorCoordinates_apply]
    exact (splitTiltJet i).measurable.comp
      (fullTaylorCoordinates p U).toLinearMap.continuous_of_finiteDimensional.measurable
  apply fiber_height_comparison _ _ _ _ (hb.comp hZ) hw _ (signed_joint_density_finite D δ r j A L)
  intro k hk
  let E := {z | ENNReal.ofReal k < b z}
  let W := {v | ENNReal.ofReal k < w v}
  apply Hj hl hr hj hA hL e hσ hscale p U hp x q y hx hy E W
    (measurableSet_lt measurable_const hb) (measurableSet_lt measurable_const hw)
  intro z hz
  change ENNReal.ofReal k < b z at hz
  obtain ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,hv⟩ := hh z
    ((ENNReal.ofReal_pos.mpr hk).trans hz).ne'
  refine ⟨F,P,a,ha,S,hraw,hPr,hla,hal,ha₁,?_⟩
  exact lt_of_lt_of_le hz hv

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
