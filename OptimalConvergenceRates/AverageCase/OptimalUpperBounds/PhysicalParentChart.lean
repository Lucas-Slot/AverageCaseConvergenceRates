import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentMetricJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealTiltInverse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveParentAmplitude

/-! The Hessian bounds in the hard metric control the actual Taylor
coefficients of the scaled holomorphic objective, uniformly in its frame. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frame_tensor_unit_bound {n k : ℕ} (P : StoppingInput n) (x : Fin n → ℝ)
    (V : RealFrame n) {C m : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Fin k → Fin n, |m*frameJet P x V s| ≤ C) (y : Fin n → ℝ) (hy : ‖y‖ ≤ 1) :
    |m*iteratedFDeriv ℝ k (realChartValue P.f) x (fun _ ↦ V y)| ≤ (n:ℝ)^k*C := by
  let T := (iteratedFDeriv ℝ k (realChartValue P.f) x).compContinuousLinearMap
    (fun _ ↦ V.toContinuousLinearEquiv.toContinuousLinearMap)
  have he := basis_tensor_expansion T (fun _ ↦ y)
  change |m*T (fun _ ↦ y)| ≤ _
  rw [he,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _s : Fin k → Fin n, C := by
         apply sum_le_sum
         intro s _
         rw [← mul_assoc,abs_mul,Finset.abs_prod]
         apply (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦
           (norm_le_pi_norm y (s j)).trans hy))).trans
         exact h s
       _ = _ := by simp

def parentChartMap {n : ℕ} (δ : ℝ) (V : RealFrame n) := (δ:ℂ) • complexFrame V

def parentChart {n : ℕ} (P : StoppingInput n) (a δ : ℝ) (x : Fin n → ℝ) (V : RealFrame n)
    (z : Fin n → ℂ) := ((a^4)⁻¹:ℝ) • P.f (realSlice x+parentChartMap δ V z)

def parentChartSeries {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ)
    (a δ : ℝ) (V : RealFrame n) := (((a^4)⁻¹:ℝ):ℂ) • p.compContinuousLinearMap (parentChartMap δ V)

theorem parentChart_series {n : ℕ} (P : StoppingInput n) (a δ : ℝ) (x : Fin n → ℝ) (V : RealFrame n)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x)) :
    HasFPowerSeriesAt (parentChart P a δ x V) (parentChartSeries p a δ V) 0 := by
  let g (z : Fin n → ℂ) := P.f (realSlice x+z)
  have hs : HasFPowerSeriesAt g p (parentChartMap δ V 0) := by
    simpa [g,add_comm] using hp.comp_sub (-realSlice x)
  exact (hs.compContinuousLinearMap (u := parentChartMap δ V)).const_smul (c := (((a^4)⁻¹:ℝ):ℂ))

theorem parentChart_quadratic {n : ℕ} (P : StoppingInput n) (a δ : ℝ) {x : Fin n → ℝ}
    (hx : ‖x‖ < (P.L:ℝ)) (V : RealFrame n) {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p (realSlice x)) (y : Fin n → ℝ) :
    2*directionalCoeff (parentChartSeries p a δ V) (realSlice y) 2 =
      δ^2*((a^4)⁻¹*iteratedFDeriv ℝ 2 (realChartValue P.f) x (fun _ ↦ V y)) := by
  obtain ⟨R,H⟩ := hp
  have h := H.factorial_smul (realSlice (V y)) 2
  have hr := realSlice_tensor (k := 2) isOpen_ball (fun z hz ↦ P.family.analytic z (ball_subset_closedBall hz))
    x (by rwa [mem_ball_zero_iff,norm_realSlice_eq]) (fun _ ↦ V y)
  have hcoeff : 2*directionalCoeff p (realSlice (V y)) 2 =
      iteratedFDeriv ℝ 2 (realChartValue P.f) x (fun _ ↦ V y) := by
    change 2*directionalCoeff p (realSlice (V y)) 2 =
      iteratedFDeriv ℝ 2 (fun z ↦ (P.f (realSlice z)).re) x (fun _ ↦ V y)
    rw [hr]
    simpa [directionalCoeff,Nat.factorial_succ,two_nsmul,two_mul] using congrArg Complex.re h
  have he : directionalCoeff (parentChartSeries p a δ V) (realSlice y) 2 =
      (a^4)⁻¹*(directionalCoeff p (realSlice (V y)) 2*δ^2) := by
    change ((((a^4)⁻¹:ℝ):ℂ) * p 2 (fun _ ↦ (δ:ℂ) • complexFrame V (realSlice y))).re = _
    rw [complexFrame_real,Complex.mul_re]
    simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
    have h' := directionalCoeff_smul p (realSlice (V y)) 2 δ
    change (a^4)⁻¹*directionalCoeff p ((δ:ℂ) • realSlice (V y)) 2 = _
    rw [h']
  rw [he,← hcoeff]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
