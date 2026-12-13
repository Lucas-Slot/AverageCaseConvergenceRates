import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentGradientVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentDisplacements

/-! The normalized Hessian sends a displacement to its own hard coordinate.
Consequently the true hard gradient at every sampled center is quadratic in
the relative stopping scale. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realSlice_single_one {n : ℕ} (i : Fin n) :
    realSlice (Pi.single i (1:ℝ))=Pi.single i (1:ℂ) := by
  funext j
  by_cases h : i=j <;> simp [realSlice,Pi.single_apply,h]

theorem parent_hard_gradient {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} (hx : ‖x‖ < (P.L:ℝ)) {W V : RealFrame n} {c : ℝ} (h : HardBlockAt P T x W c)
    {a δ : ℝ} {d : Fin n → ℝ} (hcol : ∀ i, frameColumn V i=d i • frameColumn W i)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (i : Fin n) (hi : 2 ≤ i.val) :
    let f := parentChart P a δ x V
    fderiv ℂ f 0 (Pi.single i 1)=0 ∧ ∀ v, fderiv ℂ (fderiv ℂ f) 0 v (Pi.single i 1)=(δ:ℂ)^2*v i := by
  intro f
  have h₀ := h.stationary i hi
  have hz : frameJet P x V (firstAxis i)=0 := by
    simp only [frameJet,iteratedFDeriv_one_apply,firstAxis,hcol,map_smul] at h₀ ⊢
    rw [h₀,smul_zero]
  have hg := parentChart_tensor P a δ hx V (firstAxis i)
  simp only [iteratedFDeriv_one_apply,firstAxis,realSlice_single_one,hz,mul_zero,ofReal_zero] at hg
  refine ⟨hg,?_⟩
  have he (j : Fin n) : fderiv ℂ (fderiv ℂ f) 0 (Pi.single j 1) (Pi.single i 1) =
      (δ:ℂ)^2*(if i=j then 1 else 0) := by
    have H := parentChart_tensor P a δ hx V (secondAxes i j)
    rw [show (a^4)⁻¹*δ^2*frameJet P x V (secondAxes i j)=δ^2*((a^4)⁻¹*frameJet P x V (secondAxes i j)) by ring,
      hhard i j hi] at H
    simpa [f,iteratedFDeriv_two_apply,secondAxes,firstAxis,realSlice_single_one,apply_ite Complex.ofReal] using H
  intro v
  have hv : ∑ j : Fin n, v j • (Pi.single j (1:ℂ) : Fin n → ℂ)=v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  calc _ = fderiv ℂ (fderiv ℂ f) 0 (∑ j, v j • (Pi.single j (1:ℂ) : Fin n → ℂ)) (Pi.single i 1) := by rw [hv]
       _ = _ := by
         simp [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,he,
           smul_eq_mul,mul_ite,mul_comm]

theorem sampled_parent_hard_gradient {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} (hx : ‖x‖ < (P.L:ℝ)) {W V : RealFrame n} {c : ℝ} (h : HardBlockAt P T x W c)
    {a δ M B H σ : ℝ} {d : Fin n → ℝ} (hcol : ∀ i, frameColumn V i=d i • frameColumn W i)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hσ : 0 ≤ σ) {v : Fin n → ℂ} (hv : ‖v‖ ≤ B*σ)
    (hsmall : B*σ ≤ 1/16) (i : Fin n) (hi : 2 ≤ i.val) (hv' : ‖v i‖ ≤ H*σ^2) :
    ‖fderiv ℂ (parentChart P a δ x V) v (Pi.single i 1)‖ ≤ (4096*M*B^2+δ^2*H)*σ^2 := by
  obtain ⟨hg,hh⟩ := parent_hard_gradient hx h hcol hhard i hi
  have h' := translated_hard_gradient hf hb hM hB hσ hv hsmall i hv' hg (hh v)
  simpa [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
