import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHardGradient

/-! Operator-norm comparison of the full sampled Hessian with the hard metric.
This bound applies after arbitrary changes of basis in the hard subspace. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev ComplexHessian (n : ℕ) := (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) →L[ℂ] ℂ)

def hardIdentity (n : ℕ) (d : ℂ) : ComplexHessian n :=
  ∑ i : Fin n, if 2 ≤ i.val then d •
    ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).smulRight (ContinuousLinearMap.proj i)) else 0

theorem hardIdentity_apply {n : ℕ} (d : ℂ) (v w : Fin n → ℂ) :
    hardIdentity n d v w=∑ i, if 2 ≤ i.val then d*v i*w i else 0 := by
  simp only [hardIdentity,ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp [smul_eq_mul,mul_assoc]

theorem complexHessian_norm {n : ℕ} (T : ComplexHessian n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖T (Pi.single i 1) (Pi.single j 1)‖ ≤ C) : ‖T‖ ≤ (n:ℝ)^2*C := by
  have he (v : Fin n → ℂ) : ∑ j : Fin n, v j • (Pi.single j (1:ℂ) : Fin n → ℂ)=v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  have hnorm : 0 ≤ (n:ℝ)^2*C := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hnorm
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnorm (norm_nonneg v))
  intro w
  have hh : T v w=∑ i, ∑ j, (v i*w j)*T (Pi.single i 1) (Pi.single j 1) := by
    calc _ = T (∑ i, v i • Pi.single i 1) (∑ j, w j • Pi.single j 1) := by rw [he,he]
         _ = _ := by simp [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
                     Finset.mul_sum,smul_eq_mul,mul_assoc]
                     rw [sum_comm]; simp only [mul_left_comm]
  rw [hh]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (‖v‖*‖w‖)*C := by
         apply sum_le_sum
         intro i _
         apply (norm_sum_le ..).trans
         apply sum_le_sum
         intro j _
         simp only [norm_mul]
         exact mul_le_mul (mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w j) (norm_nonneg _) (norm_nonneg _))
           (h i j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
       _ = _ := by simp; ring

theorem parent_hessian_variation {n : ℕ} {P : StoppingInput n} {x : Fin n → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) {V : RealFrame n} {a δ A σ M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hsoft : ∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2)
    (hhard : ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0)
    (hf : AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)))
    (hb : ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ 1/16) :
    let f := parentChart P a δ x V
    ‖fderiv ℂ (fderiv ℂ f) z-hardIdentity n ((δ:ℂ)^2)‖ ≤
      (n:ℝ)^2*(δ^2*(A*σ^2))+64^3*M*‖z‖ := by
  intro f
  let T := hardIdentity n ((δ:ℂ)^2)
  have he (j i : Fin n) : T (Pi.single j 1) (Pi.single i 1)=
      (if 2 ≤ i.val then (δ:ℂ)^2*(if i=j then 1 else 0) else 0) := by
    rw [show T=hardIdentity n ((δ:ℂ)^2) from rfl,hardIdentity_apply]
    rw [sum_eq_single i]
    · by_cases hi : 2 ≤ i.val <;> by_cases hij : i=j <;> simp [hi,hij,Ne.symm,Pi.single_apply,eq_comm]
    · intro k _ hki
      simp [Pi.single_apply,hki,Ne.symm hki]
    · simp
  have h0 : ‖fderiv ℂ (fderiv ℂ f) 0-T‖ ≤ (n:ℝ)^2*(δ^2*(A*σ^2)) := by
    apply complexHessian_norm _ (by positivity)
    intro j i
    change ‖fderiv ℂ (fderiv ℂ f) 0 (Pi.single j 1) (Pi.single i 1)-T (Pi.single j 1) (Pi.single i 1)‖ ≤ _
    have H := parentChart_tensor P a δ hx V (secondAxes i j)
    rw [show (a^4)⁻¹*δ^2*frameJet P x V (secondAxes i j)=δ^2*((a^4)⁻¹*frameJet P x V (secondAxes i j)) by ring] at H
    simp only [iteratedFDeriv_two_apply,secondAxes,Fin.cons_zero,Fin.cons_one,firstAxis,realSlice_single_one] at H
    rw [H,he]
    change ‖((δ^2*((a^4)⁻¹*frameJet P x V (secondAxes i j)) : ℝ):ℂ)-_‖ ≤ _
    by_cases hi : 2 ≤ i.val
    · rw [hhard i j hi,if_pos hi]
      split_ifs <;> simp <;> positivity
    · rw [if_neg hi,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hsoft i j (by omega)) (sq_nonneg _)
  have H := (chart_derivative_variation (by norm_num : (0:ℝ)<1/32)
    (fun u hu ↦ hf u (ball_subset_closedBall hu)) (fun u hu ↦ hb u (ball_subset_closedBall hu))
    (x := 0) (y := z) (mem_ball_self (by norm_num)) (mem_ball_zero_iff.mpr (by linarith))).2
  simp only [sub_zero] at H
  have hvar : ‖fderiv ℂ (fderiv ℂ f) z-fderiv ℂ (fderiv ℂ f) 0‖ ≤ 64^3*M*‖z‖ := by
    convert H using 1 <;> norm_num
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℂ (fderiv ℂ f) 0) _).trans
  linarith only [h0,hvar]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
