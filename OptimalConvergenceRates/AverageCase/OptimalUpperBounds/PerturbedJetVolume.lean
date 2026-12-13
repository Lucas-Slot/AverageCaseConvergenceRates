import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! A true jet map whose derivative is close to an invertible linear
translation on every segment has a volume bound on arbitrarily thin
output sets. The constants are uniform over determinant-one reference
maps with bounded inverse. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem perturbed_jet_volume (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      |LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 →
      ‖(A.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ ≤ K →
      ∀ (s E Q : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin n → ℝ)), Convex ℝ s → E ⊆ s →
      (∀ x ∈ s, DifferentiableAt ℝ F x ∧ ‖fderiv ℝ F x - A.toContinuousLinearMap‖ ≤ ε) →
      MapsTo F E Q → volume E ≤ 2*volume Q := by
  let L := ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hL : L.det = 1 := by change LinearMap.det (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1; simp
  have hdet : ((1/2 : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal |L.det| := by
    rw [hL,abs_one,ENNReal.ofReal_one]
    exact_mod_cast (by norm_num : (1/2 : ℝ≥0) < 1)
  obtain ⟨η,hη,hpos⟩ := ((mul_le_addHaar_image_of_lt_det volume L hdet).and self_mem_nhdsWithin).exists
  have he : 0 < (η : ℝ) := hpos
  let ε := (η : ℝ)/(K+1)
  have hε : 0 < ε := div_pos he (by positivity)
  refine ⟨ε,hε,?_⟩
  intro A hA hnorm s E Q F hs hE hd hQ
  let g (x : Fin n → ℝ) := F x - A x
  have hg (x) (hx : x ∈ s) : HasFDerivWithinAt g (fderiv ℝ F x - A.toContinuousLinearMap) s x :=
    ((hd x hx).1.hasFDerivAt.sub (A.toContinuousLinearMap.hasFDerivAt)).hasFDerivWithinAt
  have happrox : ApproximatesLinearOn (F ∘ A.symm) L (A '' E) η := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hh := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg (fun x hx ↦ (hd x hx).2) (hE hy) (hE hx)
    have hxy : ‖x-y‖ ≤ K*‖A x-A y‖ := by
      have hh' := A.symm.toContinuousLinearMap.le_of_opNorm_le hnorm (A x-A y)
      simpa only [ContinuousLinearEquiv.coe_coe,map_sub,ContinuousLinearEquiv.symm_apply_apply] using hh'
    have h₀ := mul_le_mul_of_nonneg_left hxy hε.le
    have h₁ : ε*K ≤ η := by
      apply le_trans (mul_le_mul_of_nonneg_left (by linarith : K ≤ K+1) hε.le)
      exact (div_mul_cancel₀ _ (by positivity : K+1 ≠ 0)).le
    simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearMap.id_apply,L]
    have heq : F x - F y - (A x - A y) = g x - g y := by dsimp [g]; abel
    rw [heq]
    exact hh.trans (h₀.trans ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))))
  have h := hη (A '' E) (F ∘ A.symm) happrox
  have hi : (F ∘ A.symm) '' (A '' E) ⊆ Q := by rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩; simpa using hQ hx
  rw [Measure.addHaar_image_continuousLinearEquiv, hA, ENNReal.ofReal_one,one_mul] at h
  have hh := mul_le_mul_of_nonneg_left (h.trans (measure_mono hi)) (bot_le : 0 ≤ (2 : ℝ≥0∞))
  have htwo : (2 : ℝ≥0∞)*((1/2 : ℝ≥0) : ℝ≥0∞) = 1 := by exact_mod_cast (by norm_num : (2 : ℝ≥0)*(1/2)=1)
  simpa only [←mul_assoc,htwo,one_mul] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
