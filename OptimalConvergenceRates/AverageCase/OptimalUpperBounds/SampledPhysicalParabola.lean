import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledCentralParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatCentralParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledInverseFifth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledCentralGradient

/-! The fourth and fifth of the actual planar residual, in the enlarged
physical frame before the inverse coordinate change. Both central axes
use the physical Hessian and cubic of the unmodified sampled objective. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_physical_parabolic_jets (h : ℕ) {R t J M V U₀ Z : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hU : 0 ≤ U₀) (hZ : 0 ≤ Z) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ {d : ℕ}, 2 ≤ d →
      ∀ {a δ c B H Q : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (u : Fin 2 → ℝ),
      let σ := P.r/a
      (∀ i j, |((coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)).trans U) (Pi.single j 1) i| ≤ Z) →
      ‖u‖ ≤ U₀ → σ ≤ 1 → σ ≤ t/4 → J*σ^2 ≤ min R (t/8)/4 →
      let ℓ := centralHardTangent S.f S.hessian_bound (realSlice u)
      let w := centralHardBend S.f S.hessian_bound ℓ
      ‖ℓ‖ ≤ K ∧ ‖w‖ ≤ K ∧
      |iteratedFDeriv ℝ 4 (realChartValue S.b) 0 (fun _ ↦ u)/24-(parabolaQuarticValue S.f 0 ℓ w).re| ≤ C*σ^2 ∧
      |iteratedFDeriv ℝ 5 (realChartValue S.b) 0 (fun _ ↦ u)/120-(parabolaFifthValue S.f 0 ℓ w).re| ≤ C*σ^2 := by
  obtain ⟨C,K,hC,hK,hs⟩ := sampled_central_parabolic_jets h hR ht hJ hM hU
  let G := 2*(8*(V+2*M/(t/2)^4))+(1+h:ℝ)*M
  let D := flagInverseFifthConstant (3+h) Z
  have hD : 0 ≤ D := by dsimp [D,flagInverseFifthConstant]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let C' := C+(G+1)*D*(K+K)^5
  have hC' : C ≤ C' := le_add_of_nonneg_right (by positivity)
  refine ⟨C',K,hC.trans_le hC',hK,?_⟩
  intro d hd a δ c B H Q ha hδ p U F P S u σ hframe hu hσ₁ hσt hsep ℓ w
  have hσ : 0 < σ := div_pos P.threshold_pos ha
  have hsz : σ < t := by linarith
  obtain ⟨hH,hl,hw,h₄,h₅⟩ := hs S u hu hσ₁ hsz hsep
  let I (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := (packFlagProduct h).symm (S.I (packFlagProduct h z))
  obtain ⟨hI,hI₀,hflat⟩ := sampled_inverse_fifth_germ hd S hR hZ hframe
  obtain ⟨htan,hbend⟩ := central_axes_of_flat_change (I := I) S.analytic_objective hI hI₀
    hD hflat S.hessian_bound hH (realSlice u)
  change centralHardTangent S.normalizedObjective hH (realSlice u)=ℓ at htan
  change centralHardBend S.normalizedObjective hH ℓ=w at hbend
  rw [htan] at hl hw h₄ h₅
  rw [hbend] at hw h₄ h₅
  have hgrad : ‖fderiv ℂ S.f 0‖ < (G+1)*σ^2 := by
    have hh := sampled_central_gradient S ht hM hV hσt hσ₁
    change ‖fderiv ℂ S.f 0‖ ≤ G*σ^2 at hh
    nlinarith only [hh,sq_pos_of_pos hσ]
  obtain ⟨hq,hf⟩ := parabola_values_of_flat_change (I := I) S.analytic_objective hI hI₀ hD hgrad hflat ℓ w
  change parabolaQuarticValue S.normalizedObjective 0 ℓ w=_ at hq
  rw [hq] at h₄
  have hdf := (Complex.abs_re_le_norm (parabolaFifthValue S.normalizedObjective 0 ℓ w-parabolaFifthValue S.f 0 ℓ w)).trans hf
  have hcap : (G+1)*σ^2*D*(‖ℓ‖+‖w‖)^5 ≤ (G+1)*σ^2*D*(K+K)^5 := by gcongr
  refine ⟨hl,hw,h₄.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)),?_⟩
  rw [Complex.sub_re] at hdf
  apply (abs_sub_le _ (parabolaFifthValue S.normalizedObjective 0 ℓ w).re _).trans
  exact (add_le_add h₅ (hdf.trans hcap)).trans_eq (by dsimp only [C']; ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
