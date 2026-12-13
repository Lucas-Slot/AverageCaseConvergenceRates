import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatGermTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaJetVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardTangentAtOrigin

/-! The inverse tilt leaves the central tangent, bend and parabolic
fourth unchanged. Its fifth-order error is proportional to the small
physical gradient at the same center. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem parabola_values_of_flat_change {f : E → ℂ} {I : E → E} (hf : AnalyticAt ℂ f 0)
    (hI : AnalyticAt ℂ I 0) (hI₀ : I 0=0) {C e : ℝ} (hC : 0 ≤ C) (hgrad : ‖fderiv ℂ f 0‖ < e)
    (hflat : ∀ᶠ x in 𝓝 0, ‖I x-x‖ ≤ C*‖x‖^5) (ℓ w : E) :
    parabolaQuarticValue (f ∘ I) 0 ℓ w=parabolaQuarticValue f 0 ℓ w ∧
    ‖parabolaFifthValue (f ∘ I) 0 ℓ w-parabolaFifthValue f 0 ℓ w‖ ≤ e*C*(‖ℓ‖+‖w‖)^5 := by
  let v (z : ℂ) := z • ℓ+z^2 • w
  have hv : AnalyticAt ℂ v 0 := (analyticAt_id.smul analyticAt_const).add ((analyticAt_id.pow 2).smul analyticAt_const)
  have hz : v 0 = 0 := by simp [v]
  have hc : AnalyticAt ℂ (f ∘ I) 0 := (hI₀.symm ▸ hf).comp hI
  obtain ⟨p,hp⟩ := (show AnalyticAt ℂ (f ∘ I) (v 0) by rwa [hz]).comp hv
  obtain ⟨q,hq⟩ := (show AnalyticAt ℂ f (v 0) by rwa [hz]).comp hv
  have H := flat_parabola_fifth hf hI.continuousAt hI₀ hC hgrad hflat ℓ w hp hq
  have hp' : HasFPowerSeriesAt (fun z : ℂ ↦ (f ∘ I) ((0:E)+(z • ℓ+z^2 • w))) p 0 := by simpa only [zero_add,Function.comp_def,v] using hp
  have hq' : HasFPowerSeriesAt (fun z : ℂ ↦ f ((0:E)+(z • ℓ+z^2 • w))) q 0 := by simpa only [zero_add,Function.comp_def,v] using hq
  constructor
  · exact (parabola_quartic_tensor hc hp').symm.trans ((H.1 4 le_rfl).trans (parabola_quartic_tensor hf hq'))
  · exact (show p.coeff 5=parabolaFifthValue (f ∘ I) 0 ℓ w from parabola_fifth_tensor hc hp') ▸
      (show q.coeff 5=parabolaFifthValue f 0 ℓ w from parabola_fifth_tensor hf hq') ▸ H.2

private theorem central_nested_rows {f g : E → ℂ}
    (h₂ : iteratedFDeriv ℂ 2 f 0=iteratedFDeriv ℂ 2 g 0) (h₃ : iteratedFDeriv ℂ 3 f 0=iteratedFDeriv ℂ 3 g 0) :
    fderiv ℂ (fderiv ℂ f) 0=fderiv ℂ (fderiv ℂ g) 0 ∧
    fderiv ℂ (fderiv ℂ (fderiv ℂ f)) 0=fderiv ℂ (fderiv ℂ (fderiv ℂ g)) 0 := by
  constructor
  · apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    have H := congrArg (fun T : E [×2]→L[ℂ] ℂ ↦ T ![u,v]) h₂
    change iteratedFDeriv ℂ 2 f 0 ![u,v]=iteratedFDeriv ℂ 2 g 0 ![u,v] at H
    simpa only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] using H
  · apply ContinuousLinearMap.ext; intro u
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have H := congrArg (fun T : E [×3]→L[ℂ] ℂ ↦ T ![u,v,w]) h₃
    change iteratedFDeriv ℂ (2+1) f 0 ![u,v,w]=iteratedFDeriv ℂ (2+1) g 0 ![u,v,w] at H
    have hu : Fin.init ![u,v,w] (0 : Fin 2)=u := rfl
    have hv : Fin.init ![u,v,w] (1 : Fin 2)=v := rfl
    have hw : ![u,v,w] (Fin.last 2)=w := rfl
    simpa only [iteratedFDeriv_succ_apply_right (n := 2),iteratedFDeriv_two_apply,hu,hv,hw] using H

theorem central_axes_of_flat_change {n : ℕ} {f : HardAmbient E n → ℂ} {I : HardAmbient E n → HardAmbient E n}
    (hf : AnalyticAt ℂ f 0) (hI : AnalyticAt ℂ I 0) (hI₀ : I 0=0)
    {C : ℝ} (hC : 0 ≤ C) (hflat : ∀ᶠ x in 𝓝 0, ‖I x-x‖ ≤ C*‖x‖^5)
    (hfH : ‖fiberHessian f 0-diagonalHessian n 2‖ ≤ 1) (hgH : ‖fiberHessian (f ∘ I) 0-diagonalHessian n 2‖ ≤ 1)
    (u : E) :
    let ℓ := centralHardTangent f hfH u
    centralHardTangent (f ∘ I) hgH u=ℓ ∧ centralHardBend (f ∘ I) hgH ℓ=centralHardBend f hfH ℓ := by
  intro ℓ
  obtain ⟨h₂,h₃⟩ := central_nested_rows (flat_composition_tensors hf hI hI₀ hC hflat (by decide : 2 < 5))
    (flat_composition_tensors hf hI hI₀ hC hflat (by decide : 3 < 5))
  have he : hardHessianEquiv (f ∘ I) 0 hgH=hardHessianEquiv f 0 hfH := by
    apply ContinuousLinearEquiv.ext
    funext v
    rw [hardHessianEquiv_apply,hardHessianEquiv_apply,h₂]
  exact ⟨by simp only [ℓ,centralHardTangent,he,h₂], by simp only [centralHardBend,he,h₃]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
