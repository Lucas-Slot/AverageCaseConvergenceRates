import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ReferenceHardPlane

/-! Uniform hard derivative windows on an entire fixed Taylor fiber in one
reference frame. The sampled forms may have distinct stopping witnesses. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem reference_hard_bounds (h d : ℕ) (hd : 1 ≤ d) {c δ R t M L : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b B H J Q V : ℝ}
        (ha : 0 < a) (hb : 0 < b), a ≤ 1 →
        ∀ (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
          (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
          a ≤ 2*b → b ≤ 2*a → G-F ∈ hardPlaneKernel p U → ∀ v, ‖v‖ ≤ r →
          let g := S.referenceObjective G
          AnalyticAt ℂ g v ∧ ‖fiberGradient g v‖ ≤ C*((P.r/a)^2+‖v‖) ∧
            ‖fiberHessian g v-diagonalHessian (1+h) 2‖ ≤ 1/8+C*‖v‖ := by
  obtain ⟨r,hr,H⟩ := reference_objective_control (c := c) (L := L) h d hd hδ hR ht hM
  let C₂ := (2/(r/8))^2*(16*M)
  let C₃ := (2/(r/8))^3*(16*M)
  let C := 1+M+C₂+C₃
  have h₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have h₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨r/4,C,by positivity,hC,?_⟩
  intro p U hp F G P P' a b B H₀ J Q V ha hb ha₁ S S' hab hba hGF v hv g
  obtain ⟨hga,hgb⟩ := H hp ha hb ha₁ S S' hab hba hGF
  obtain ⟨hg₀,hh₀⟩ := reference_hard_jets (by omega) S hGF hR ht hr hga
  obtain ⟨hgrad,hhess⟩ := chart_derivative_variation (by positivity : 0 < r/8) hga hgb (x := 0) (y := v)
    (mem_ball_self (by linarith)) (mem_ball_zero_iff.mpr (by linarith))
  rw [sub_zero] at hgrad hhess
  obtain ⟨_,_,hsg,hsh,_⟩ := S.physical_jets
  have hgv : ‖fiberGradient g v-fiberGradient g 0‖ ≤ C₂*‖v‖ := by
    change ‖hardGradientEval _ _ _-hardGradientEval _ _ _‖ ≤ _
    rw [←map_sub]
    exact (hardGradientEval_bound _).trans hgrad
  have hhv := (fiberHessian_variation g v).trans hhess
  refine ⟨hga _ (mem_ball_zero_iff.mpr (by linarith)),?_,?_⟩
  · have H' := norm_add_le (fiberGradient g v-fiberGradient g 0) (fiberGradient g 0)
    rw [sub_add_cancel] at H'
    have h₁ : ‖fiberGradient g 0‖ ≤ M*(P.r/a)^2 := hg₀ ▸ hsg
    have hc₂ : C₂ ≤ C := by dsimp [C]; linarith
    have hcM : M ≤ C := by dsimp [C]; linarith
    nlinarith only [H',h₁,hgv,mul_le_mul_of_nonneg_right hcM (sq_nonneg (P.r/a)),
      mul_le_mul_of_nonneg_right hc₂ (norm_nonneg v)]
  · have H' := norm_add_le (fiberHessian g v-fiberHessian g 0) (fiberHessian g 0-diagonalHessian (1+h) 2)
    rw [sub_add_sub_cancel] at H'
    have h₁ : ‖fiberHessian g 0-diagonalHessian (1+h) 2‖ ≤ 1/8 := hh₀ ▸ hsh.trans (min_le_right ..)
    have hc₃ : C₃ ≤ C := by dsimp [C]; linarith
    change ‖fiberHessian g v-fiberHessian g 0‖ ≤ C₃*‖v‖ at hhv
    linarith only [H',h₁,hhv,mul_le_mul_of_nonneg_right hc₃ (norm_nonneg v)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
