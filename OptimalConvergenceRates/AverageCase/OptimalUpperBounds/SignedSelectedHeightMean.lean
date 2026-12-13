import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedJointHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedVertexHeightMean

/-! A selected micro-center on a fixed signed chart. The raw sample
height only needs an eventual local bound. The Gaussian integration
uses the common joint density before the center thickening is removed. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_selected_height_mean (h d : ℕ) (hd : 4 ≤ 2*d) {c B R t H J M Q V δ P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hP : 0 ≤ P₀) (L₀ : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L : ℝ}, 0 < l → (hr : 0 < r) → (hj : 0 < j) → 0 < A → 0 < L →
      ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ L₀ →
      let f := softFlagEmbedding h
      let i := slopeIndexEquiv (by omega : 1 ≤ 2*d) f
      let Z (F : Form ((3+h)+1) (2*d)) := splitTiltJet i (projectiveTaylorBlock le_rfl p U F)
      ∀ (q : Fin 2 → ℝ) (b : Form ((3+h)+1) (2*d) → ℝ≥0∞)
        (a : ℕ → (TiltPlane × (slopeComplement (by omega : 1 ≤ 2*d) f → ℝ)) × (Fin 2 → ℝ) → ℝ≥0∞)
        (w : ℕ → (Fin 2 → ℝ) × SignedJointOutput h hd → ℝ≥0∞) (ε : ℕ → ℝ) (K : ℝ≥0∞),
      (∀ n, Measurable (a n)) → (∀ n, Measurable (w n)) → (∀ n, 0 < ε n) →
      (∀ F, b F ≠ 0 → ∀ᶠ n in atTop, ∃ d : Fin 2 → ℝ, ∀ y ∈ closedBall d (ε n), b F ≤ a n (Z F,y)) →
      (∀ n z y, a n (z,y) ≠ 0 → ‖q+L • y‖ ≤ P₀ ∧
        SignedJointSection hd p U l hr hδ hj c B R t H J M Q V A e L (q+L • y) q y
          {v | a n (z,y) ≤ w n (y,v)} z) →
      (∀ n, (∫⁻ s, w n s) ≤ ENNReal.ofReal ((2*ε n)^2)*K) →
      ∃ b' : Form ((3+h)+1) (2*d) → ℝ≥0∞, Measurable b' ∧ (∀ F, b F ≤ b' F) ∧
        (∫⁻ F, b' F ∂law ((3+h)+1) (2*d)) ≤ signedJointDensity D δ r j A L*K := by
  obtain ⟨η,D,hη,hD,Hj⟩ := signed_joint_height_mean (c := c) (B := B) (Q := Q) (V := V)
    h d hd hδ hR ht hH hJ hM hP L₀
  refine ⟨η,D,hη,hD,?_⟩
  intro l r j A L hl hr hj hA hL e hσ hscale p U hp f i Z q b a w ε K ha hw hε hvertex hraw hcost
  let μ := law ((3+h)+1) (2*d)
  let J₀ := signedJointDensity D δ r j A L
  have hZ : Measurable Z := by
    change Measurable (fun F ↦ splitTiltJet i (projectiveTaylorBlock le_rfl p U F))
    simp_rw [←fullTaylorCoordinates_apply]
    exact (splitTiltJet i).measurable.comp
      (fullTaylorCoordinates p U).toLinearMap.continuous_of_finiteDimensional.measurable
  let g (n : ℕ) (z : Form ((3+h)+1) (2*d) × (Fin 2 → ℝ)) := a n (Z z.1,z.2)
  have hg (n : ℕ) : Measurable (g n) := (ha n).comp ((hZ.comp measurable_fst).prodMk measurable_snd)
  apply selected_vertex_height_mean μ b g hg ε hε (J₀*K) hvertex
  intro n
  have hfixed (y : Fin 2 → ℝ) : (∫⁻ F, a n (Z F,y) ∂μ) ≤ J₀*(∫⁻ v, w n (y,v)) := by
    by_cases hxy : ‖q+L • y‖ ≤ P₀
    · exact Hj hl hr hj hA hL e hσ hscale p U hp (q+L • y) q y hxy hxy
        (fun z ↦ a n (z,y)) (fun v ↦ w n (y,v)) ((ha n).comp measurable_prodMk_right)
        ((hw n).comp measurable_prodMk_left) (fun z hz ↦ (hraw n z y hz).2)
    · have hzero (F) : a n (Z F,y)=0 := by by_contra hn; exact hxy (hraw n (Z F) y hn).1
      simp only [hzero,lintegral_zero,zero_le]
  rw [lintegral_prod_symm _ (hg n).aemeasurable]
  apply (lintegral_mono hfixed).trans
  rw [lintegral_const_mul' _ _ (signed_joint_density_finite D δ r j A L),←lintegral_prod _ (hw n).aemeasurable]
  exact (mul_le_mul_of_nonneg_left (hcost n) bot_le).trans_eq (mul_left_comm ..)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
