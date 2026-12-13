import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentHessianVariation

/-! The full sampled gradient in the parent metric. Taking a bounded
graph over the hard axes preserves the quadratic displacement estimate. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem complexCovector_norm {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖T (Pi.single i 1)‖ ≤ A) : ‖T‖ ≤ (n:ℝ)*A := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have he : ∑ i, w i • (Pi.single i (1:ℂ) : Fin n → ℂ)=w := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  calc ‖T w‖ = ‖∑ i, w i • T (Pi.single i 1)‖ := by conv_lhs => rw [← he,map_sum]; simp only [map_smul]
       _ ≤ ∑ _i : Fin n, ‖w‖*A := (norm_sum_le ..).trans (sum_le_sum (fun i _ ↦ by
         rw [norm_smul]; exact mul_le_mul (norm_le_pi_norm w i) (h i) (norm_nonneg _) (norm_nonneg _)))
       _ = _ := by simp; ring

theorem hardIdentity_row_norm {n : ℕ} (d : ℂ) (z : Fin n → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hz : ∀ i : Fin n, 2 ≤ i.val → ‖z i‖ ≤ A) :
    ‖hardIdentity n d z‖ ≤ (n:ℝ)*(‖d‖*A) := by
  apply complexCovector_norm _ (by positivity)
  intro i
  rw [hardIdentity_apply,sum_eq_single i]
  · split_ifs with h
    · simpa only [Pi.single_eq_same,mul_one,norm_mul] using mul_le_mul_of_nonneg_left (hz i h) (norm_nonneg d)
    · simp [mul_nonneg (norm_nonneg _) hA]
  · intro j _ hji
    simp [Pi.single_apply,hji,Ne.symm hji]
  · simp

theorem full_parent_gradient {n : ℕ} {P : StoppingInput n} {x : Fin n → ℝ} (hx : ‖x‖ < (P.L:ℝ))
    {V : RealFrame n} {a δ A B H σ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hg : ∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ w ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V w‖ ≤ M)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ min (1/16) (B*σ)) (hhz : ∀ i : Fin n, 2 ≤ i.val → ‖z i‖ ≤ H*σ^2) :
    ‖fderiv ℂ (parentChart P a δ x V) z‖ ≤
      (4096*M*B^2+(n:ℝ)*|δ| *A+(n:ℝ)^2*δ^2*A+(n:ℝ)*δ^2*H)*σ^2 := by
  let f := parentChart P a δ x V
  let T := hardIdentity n ((δ:ℂ)^2)
  let F := fderiv ℂ f 0
  let S := fderiv ℂ (fderiv ℂ f) 0
  have hz₀ : ‖z‖ ≤ 1/16 := hz.trans (min_le_left ..)
  have hz' : ‖z‖ ≤ B*σ := hz.trans (min_le_right ..)
  have h₀ : ‖F‖ ≤ (n:ℝ)*(|δ| *(A*σ^2)) := by
    apply complexCovector_norm _ (by positivity)
    intro i
    have H' := parentChart_tensor P a δ hx V (firstAxis i)
    simp only [firstAxis,iteratedFDeriv_one_apply,realSlice_single_one,pow_one] at H'
    change ‖fderiv ℂ f 0 (Pi.single i 1)‖ ≤ _
    rw [H',show (a^4)⁻¹*δ*frameJet P x V (firstAxis i)=δ*((a^4)⁻¹*frameJet P x V (firstAxis i)) by ring,
      Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left ((hg i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hσ hσ₁ (by decide : 2 ≤ 3)) hA)) (abs_nonneg _)
  have hS : ‖S-T‖ ≤ (n:ℝ)^2*(δ^2*(A*σ^2)) := by
    simpa [S,T,f] using parent_hessian_variation hx hA hM hsoft hhard hf hb (z := 0) (by norm_num)
  have hsz := ((S-T).le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) (hz₀.trans (by norm_num)))
  change ‖S z-T z‖ ≤ ‖S-T‖ at hsz
  have ht := hardIdentity_row_norm ((δ:ℂ)^2) z (by positivity : 0 ≤ H*σ^2) hhz
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  have he := parent_gradient_variation hf hb hz₀
  have he' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) (by positivity : 0 ≤ 4096*M)
  have hh := norm_add_le ((S-T) z) (T z)
  rw [ContinuousLinearMap.sub_apply,sub_add_cancel] at hh
  have hlast := norm_add_le (fderiv ℂ f z-(F+S z)) (F+S z)
  rw [sub_add_cancel] at hlast
  change ‖fderiv ℂ f z-(F+S z)‖ ≤ _ at he
  change ‖T z‖ ≤ _ at ht
  change ‖fderiv ℂ f z‖ ≤ _
  nlinarith only [hlast,norm_add_le F (S z),hh,ht,hsz,hS,h₀,he,he']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
