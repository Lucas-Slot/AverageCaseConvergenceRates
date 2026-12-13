import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalFrameRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTranslatedDepth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltedVertexFrame

/-! Uniform Taylor bounds on the translated parent that undoes a sampled
quartic's shear. Its radius and tail are controlled at the original scale. -/

noncomputable section

open Set Metric Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_normal_axes {s d : ℝ} (hs : |s| ≤ 1) (hd : 1/2 < d) :
    ‖(![1,0] : Fin 2 → ℝ)‖ ≤ 2 ∧ ‖ellipticNormalVertical s d‖ ≤ 2 := by
  have hd₀ : 0 < d := by linarith
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i; fin_cases i <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    fin_cases i <;> simp [ellipticNormalVertical,Real.norm_eq_abs,abs_of_pos hd₀,abs_div] <;>
      (try rw [inv_eq_one_div]) <;> rw [div_le_iff₀ hd₀] <;> linarith only [hs,hd]

theorem elliptic_frame_directional_bound (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L:ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    {n e : Fin 2 → ℝ} (hn : ‖n‖ ≤ 2) (he : ‖e‖ ≤ 2) (k : ℕ) {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ 1) :
    |directionalCoeff (vertexFrameSeries p n e) (realSlice y) k| ≤
      ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖*4^k := by
  let V := iteratedFDeriv ℝ k (realChartValue P.f) x
  let u := y 0 • n+y 1 • e
  have hy' (i : Fin 2) : ‖y i‖ ≤ 1 := (norm_le_pi_norm y i).trans hy
  have hu : ‖u‖ ≤ 4 := by
    have H := norm_add_le (y 0 • n) (y 1 • e)
    rw [norm_smul,norm_smul] at H
    have h₀ : ‖y 0‖*‖n‖ ≤ 1*2 := mul_le_mul (hy' 0) hn (norm_nonneg n) zero_le_one
    have h₁ : ‖y 1‖*‖e‖ ≤ 1*2 := mul_le_mul (hy' 1) he (norm_nonneg e) zero_le_one
    exact H.trans (by linarith only [h₀,h₁])
  have hk := vertex_frame_diagonal P hx hp n e y k
  change _ = V (fun _ ↦ u) at hk
  have hn' := V.le_opNorm (fun _ ↦ u)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs,←hk,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at hn'
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast k.factorial_pos)).trans
    (hn'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)))

theorem elliptic_translated_normal_parent (P : TaylorParent 2) {x : Fin 2 → ℝ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    {D τ s d : ℝ} (hD : 1 ≤ D) (hτ : 0 < τ) (hs : |s| ≤ 1) (hd : 1/2 < d)
    (hx : 2*‖x‖ ≤ (P.L:ℝ)) (hr : 1/(P.L:ℝ)^2 ≤ D*τ^2) (ht : P.K/(P.L:ℝ)^2 ≤ D*τ^2)
    (hjets : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (h₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ) :
    let E := 2*8^6*D
    let v := vertexFrameSeries p ![1,0] (ellipticNormalVertical s d)
    ∃ V : TaylorParent 2, V.f=P.f ∘ vertexFrameChart x ![1,0] (ellipticNormalVertical s d) ∧
      HasFPowerSeriesAt V.f v 0 ∧ 1/(V.L:ℝ)^2 ≤ E*τ^2 ∧ 2*V.K/(V.L:ℝ)^2 ≤ E*τ^2 ∧
      (V.K+1)*(V.L:ℝ)^4 ≤ (P.K+1)*(P.L:ℝ)^4 ∧
      (∀ k, ‖(realBinaryRow v 5).coeff k‖ ≤ E*τ) ∧
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) 5| ≤ E*τ) ∧
      ∀ k ≤ 4, ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff v (realSlice y) k| ≤ E := by
  intro E v
  obtain ⟨hn,he⟩ := elliptic_normal_axes hs hd
  obtain ⟨V,hV,hR,hT,hA⟩ := vertex_translated_parent P hD hx hn he hr ht
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hxin : ‖x‖ < (P.L:ℝ) := by linarith only [hx,hL]
  have hD₀ := zero_le_one.trans hD
  have hC : D*4^5 ≤ E := by dsimp only [E]; linarith only [hD₀]
  refine ⟨V,hV,hV ▸ vertexFrameSeries_analytic hp _ _,hR,hT,hA,?_,?_,?_⟩
  · intro k
    by_cases hk : k ≤ 5
    · have heq : k+(5-k)=5 := by omega
      have hh := vertex_frame_coeff_bound P hxin hp hn he k (5-k)
      change |(realBinaryRow v (k+(5-k))).coeff k| ≤ _ at hh
      rw [heq] at hh
      apply hh.trans
      calc _ ≤ (D*τ)*(2:ℝ)^5 := mul_le_mul_of_nonneg_right h₅ (by norm_num)
           _ = (D*2^5)*τ := by ring
           _ ≤ E*τ := mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith only [hD₀]) hτ.le
    · have hdg : (realBinaryRow v 5).natDegree ≤ 5 := binaryRow_degree _
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdg.trans_lt (by omega)),norm_zero]
      dsimp only [E]; positivity
  · intro y hy
    calc _ ≤ _ := elliptic_frame_directional_bound P hxin hp hn he 5 hy
         _ ≤ (D*τ)*4^5 := mul_le_mul_of_nonneg_right h₅ (by norm_num)
         _ = (D*4^5)*τ := by ring
         _ ≤ E*τ := mul_le_mul_of_nonneg_right hC hτ.le
  · intro k hk y hy
    apply (elliptic_frame_directional_bound P hxin hp hn he k hy).trans
    exact (mul_le_mul (hjets k hk) (pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (by omega : k ≤ 5))
      (by positivity) hD₀).trans hC

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
