import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CentralParabolaBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaJetVariation

/-! The true planar fourth and fifth at the outer origin can be tested
using the enlarged-center tangent and bend. The error has size at most
a fixed constant times the squared relative stopping scale. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_central_parabolic_jets (h : ℕ) {R t J M U₀ : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hU : 0 ≤ U₀) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ {d : ℕ} {a δ c B H Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ),
      let σ := P.r/a
      ‖u‖ ≤ U₀ → σ ≤ 1 → σ < t → J*σ^2 ≤ min R (t/8)/4 →
      let f := S.normalizedObjective
      ∃ hH : ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ 1,
        let ℓ := centralHardTangent f hH (realSlice u)
        let w := centralHardBend f hH ℓ
        ‖ℓ‖ ≤ K ∧ ‖w‖ ≤ K ∧
        |iteratedFDeriv ℝ 4 (realChartValue S.b) 0 (fun _ ↦ u)/24-(parabolaQuarticValue f 0 ℓ w).re| ≤ C*σ^2 ∧
        |iteratedFDeriv ℝ 5 (realChartValue S.b) 0 (fun _ ↦ u)/120-(parabolaFifthValue f 0 ℓ w).re| ≤ C*σ^2 := by
  let E := Fin 2 → ℂ
  let b := min R (t/8)
  have hb : 0 < b := lt_min hR (by positivity)
  obtain ⟨D,hD,hDb⟩ := chart_parabola_tensor_bounds (E := HardAmbient E (1+h)) hb hM
  let W := U₀+4*J*(1+U₀)+4*J*(1+U₀)^2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨K,L,hK,hL,hAxes⟩ := central_parabola_axes (E := E) (n := 1+h) hD.le hJ hW
  let D' := D+D*J
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  obtain ⟨C,hC,hJets⟩ := parabola_jet_variation (E := HardAmbient E (1+h)) hK hD' hL
  refine ⟨C,K,hC,hK,?_⟩
  intro d a δ c B H Q V ha hδ p U F P S u σ hu hσ₁ hσt hsep f
  have hσ : 0 < σ := div_pos P.threshold_pos ha
  have hsep' : J*σ^2 < b := hsep.trans_lt (by linarith)
  obtain ⟨s,hs,hs₁,hs₂,h₄,h₅⟩ := sampled_parabola_tensor_rows S hR ht hM hsep' u
  let x := ((0:E),S.G 0)
  let ℓ := (realSlice u,s.coeff 1)
  let w := ((0:E),s.coeff 2)
  have hx : ‖x‖ ≤ J*σ^2 := by simpa [x,Prod.norm_def] using S.graph_bound 0 (mem_ball_self ht)
  obtain ⟨ha',hm,hh,_⟩ := S.hard_estimates hR ht hM
  obtain ⟨hB,hT,hT₀,hj,hj'⟩ := hDb f ha' hm x (hx.trans hsep)
  obtain ⟨hv,hw⟩ := sampled_curve_coeff_bounds S hJ hσt u hs
  have hS : ‖s.coeff 1‖ ≤ 4*J*(1+U₀) := by
    apply hv.trans
    calc 4*J*σ*(1+‖u‖) ≤ 4*J*1*(1+U₀) := by gcongr
         _ = _ := by ring
  have hS' : ‖s.coeff 2‖ ≤ 4*J*(1+U₀)^2 := hw.trans (by gcongr)
  have h₁ : 0 ≤ 4*J*(1+U₀) := by positivity
  have h₂ : 0 ≤ 4*J*(1+U₀)^2 := by positivity
  have hlW : ‖ℓ‖ ≤ W := by
    rw [Prod.norm_def,norm_realSlice_eq]
    exact max_le (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
  have hwW : ‖w‖ ≤ W := by
    change ‖((0:E),s.coeff 2)‖ ≤ W
    rw [Prod.norm_def]
    exact max_le (by simpa only [norm_zero] using hW) (hS'.trans (by dsimp only [W]; linarith))
  have hH : ‖fiberHessian f 0-diagonalHessian (1+h) 2‖ ≤ 1 := hh.trans (by norm_num)
  let ℓ₀ := centralHardTangent f hH (realSlice u)
  let w₀ := centralHardBend f hH ℓ₀
  obtain ⟨hWK,hℓ₀,hw₀,hd₁,hd₂⟩ := hAxes f hH x ℓ w (sq_nonneg σ)
    ((sq_le hσ.le hσ₁).trans hσ₁) hx hlW hwW rfl hs₁ hs₂ hB hT hT₀
  obtain ⟨he₄,he₅⟩ := hJets f x 0 ℓ w ℓ₀ w₀ (sq_nonneg σ) (hlW.trans hWK) (hwW.trans hWK)
    hℓ₀ hw₀ hd₁ hd₂ (fun k hk ↦ (hj' k hk).trans (by
      calc D*‖x‖ ≤ D*(J*σ^2) := mul_le_mul_of_nonneg_left hx hD.le
           _ ≤ D'*σ^2 := by dsimp only [D']; nlinarith only [mul_nonneg hD.le (sq_nonneg σ)]))
    (fun k hk ↦ (hj k hk).trans (le_add_of_nonneg_right (mul_nonneg hD.le hJ)))
  refine ⟨hH,hℓ₀,hw₀,?_,?_⟩
  · rw [h₄]
    exact (Complex.abs_re_le_norm (parabolaQuarticValue f x ℓ w-parabolaQuarticValue f 0 ℓ₀ w₀)).trans he₄
  · rw [h₅]
    exact (Complex.abs_re_le_norm (parabolaFifthValue f x ℓ w-parabolaFifthValue f 0 ℓ₀ w₀)).trans he₅

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
