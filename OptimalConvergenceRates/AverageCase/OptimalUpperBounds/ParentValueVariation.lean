import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentHessianVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealDiskTaylorJets

/-! A displacement of order σ in the soft directions and σ² in the hard
directions preserves the order-σ⁴ upper bound on the real objective.
Positivity at the reflected point eliminates both odd Taylor terms. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hardIdentity_diagonal_bound {n : ℕ} (d : ℂ) (z : Fin n → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ i : Fin n, 2 ≤ i.val → ‖z i‖ ≤ H) :
    ‖hardIdentity n d z z‖ ≤ (n:ℝ)*(‖d‖*H^2) := by
  rw [hardIdentity_apply]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i : Fin n, ‖d‖*H^2 := by
         apply sum_le_sum
         intro i _
         split_ifs with h
         · rw [norm_mul,norm_mul,mul_assoc,← sq]
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz i h) 2) (norm_nonneg _)
         · simp [mul_nonneg (norm_nonneg _) (sq_nonneg _)]
       _ = _ := by simp

theorem positive_parent_value {n : ℕ} {P : StoppingInput n} {x : Fin n → ℝ} (hx : ‖x‖ < (P.L:ℝ))
    {V : RealFrame n} {a δ A B H J σ M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M) (hσ : 0 ≤ σ)
    (hval : (parentChart P a δ x V 0).re ≤ J*σ^4)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ w ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V w‖ ≤ M)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ min (1/8) (B*σ)) (hhz : ∀ i : Fin n, 2 ≤ i.val → ‖z i‖ ≤ H*σ^2)
    (hn : 0 ≤ (parentChart P a δ x V (-z)).re) :
    (parentChart P a δ x V z).re ≤
      (2*J+(n:ℝ)^2*δ^2*A*B^2+(n:ℝ)*δ^2*H^2+1024*M*B^4)*σ^4 := by
  let f := parentChart P a δ x V
  let T := hardIdentity n ((δ:ℂ)^2)
  let S := fderiv ℂ (fderiv ℂ f) 0
  have h₀ : ‖S-T‖ ≤ (n:ℝ)^2*(δ^2*(A*σ^2)) := by
    simpa [S,T,f] using parent_hessian_variation hx hA hM hsoft hhard hf hb (z := 0) (by norm_num)
  have he := hardIdentity_diagonal_bound ((δ:ℂ)^2) z (by positivity : 0 ≤ H*σ^2) hhz
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  have hsmall := hz.trans (min_le_right ..)
  have hdiff : ‖(S-T) z z‖ ≤ ((n:ℝ)^2*(δ^2*(A*σ^2)))*(B*σ)^2 := by
    apply (((S-T) z).le_opNorm z).trans
    calc _ ≤ (‖S-T‖*‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right ((S-T).le_opNorm _) (norm_nonneg _)
         _ ≤ ((n:ℝ)^2*(δ^2*(A*σ^2)))*(B*σ)^2 := by
           rw [show (B*σ)^2=(B*σ)*(B*σ) by ring,← mul_assoc]; exact mul_le_mul (mul_le_mul h₀ hsmall (norm_nonneg _) (by positivity)) hsmall (norm_nonneg _) (by positivity)
  have hS : ‖S z z‖ ≤ ((n:ℝ)^2*δ^2*A*B^2+(n:ℝ)*δ^2*H^2)*σ^4 := by
    have H' := norm_add_le ((S-T) z z) (T z z)
    simp only [ContinuousLinearMap.sub_apply,sub_add_cancel] at H'
    change ‖T z z‖ ≤ _ at he
    simp only [ContinuousLinearMap.sub_apply] at hdiff
    nlinarith only [H',hdiff,he]
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self (by norm_num))
  have hs := positive_symmetric_value hp (R := 1/4) (by norm_num) (fun u hu ↦ (hf u (by simpa using hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ hb u (by simpa using hu)) (show ‖z‖ ≤ ((1/4:NNReal):ℝ)/2 by
      convert hz.trans (min_le_left ..) using 1 <;> norm_num) hn
  obtain ⟨_,hseries⟩ := hp
  have hess : 2*directionalCoeff p z 2=(S z z).re := by
    simpa [S,f,directionalCoeff,Nat.factorial_succ,two_nsmul,two_mul,iteratedFDeriv_two_apply] using
      congrArg Complex.re (hseries.factorial_smul z 2)
  have h₂ := (le_abs_self _).trans ((Complex.abs_re_le_norm (S z z)).trans hS)
  rw [← hess] at h₂
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,div_div_eq_mul_div] at hs
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsmall 4) (by positivity : 0 ≤ 1024*M)
  nlinarith only [hs,hval,h₂,h₄]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
