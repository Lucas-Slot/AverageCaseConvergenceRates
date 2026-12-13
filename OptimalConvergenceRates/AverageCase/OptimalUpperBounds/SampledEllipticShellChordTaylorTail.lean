import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealBinaryAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryAnalyticDivision

/-! # The holomorphic quartic Taylor error on a moving elliptic chord -/

noncomputable section
open Set Metric Complex Finset Filter
open scoped Topology ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticQuarticRemainder (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (z : Fin 2 → ℂ) := P.f z - ∑ k ∈ range 5, p k (fun _ ↦ z)

theorem elliptic_parent_quartic_error (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {R B : ℝ} (hR : 0 < R) (hL : R ≤ (P.L:ℝ)/2) (hB : 0 ≤ B)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ B)
    {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (ellipticQuarticRemainder P p) z ∧
      ‖ellipticQuarticRemainder P p z‖ ≤ 1458*B*R^5+(2*P.K/(P.L:ℝ)^2)*R^6 := by
  have hL₀ : 0 < (P.L:ℝ) := P.radius_pos
  constructor
  · apply (P.family.analytic z (mem_closedBall_zero_iff.mpr (by linarith))).sub
    apply Finset.analyticAt_fun_sum
    intro k _
    rw [show (fun y : Fin 2 → ℂ ↦ p k (fun _ ↦ y)) = _ from funext (binaryTensor_expansion (p k))]
    exact Finset.analyticAt_fun_sum _ fun s _ ↦ analyticAt_const.mul
      ((((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _).mul
        (((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _))
  have hre : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (P.f (realSlice x)).im=0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL₀] with x hx
    exact (Complex.nonneg_iff.mp (P.family.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  let y := (↑(R⁻¹):ℂ) • z
  have hy : ‖y‖ ≤ 1 := by
    rw [show ‖y‖=R⁻¹*‖z‖ by simp [y,norm_smul,Real.norm_of_nonneg hR.le]]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  have hyz : (R:ℂ) • y=z := by simp [y,smul_smul,hR.ne']
  have hz₅ : ‖p 5 (fun _ ↦ z)‖ ≤ 1458*B*R^5 := by
    have H := (p 5).map_smul_univ (fun _ ↦ (R:ℂ)) (fun _ ↦ y)
    simp only [hyz,prod_const,card_univ,Fintype.card_fin,smul_eq_mul] at H
    rw [H,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le]
    have hb := real_binary_block_bound hp hre hB h₅ y hy
    calc _ ≤ R^5*((5+1:ℕ)*(B*3^5)) := mul_le_mul_of_nonneg_left hb (pow_nonneg hR.le _)
         _ = _ := by norm_num; ring
  obtain ⟨hb,hs⟩ := directional_taylor_control hp P.radius_pos P.family.analytic.differentiableOn P.family.bound z
  have ht := geometric_taylor_remainder (hs (by linarith)) (mul_nonneg P.bound_nonneg (pow_nonneg hL₀.le _))
    (by positivity) ((div_le_iff₀ hL₀).mpr (by linarith)) hb 6
  have hh : 2*(P.K*(P.L:ℝ)^4)*(‖z‖/(P.L:ℝ))^6 = (2*P.K/(P.L:ℝ)^2)*‖z‖^6 := by field_simp
  rw [hh] at ht
  have he : ellipticQuarticRemainder P p z =
      p 5 (fun _ ↦ z) + (P.f z - ∑ k ∈ range 6, p k (fun _ ↦ z)) := by
    simp only [ellipticQuarticRemainder,show 6=5+1 by rfl,sum_range_succ]; abel
  rw [he]
  exact (norm_add_le ..).trans (add_le_add hz₅ (ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity [P.bound_nonneg]))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
