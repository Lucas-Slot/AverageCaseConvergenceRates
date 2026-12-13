import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianMatrix
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianLinear
import OptimalConvergenceRates.AverageCase.UpperBounds.ConcreteChartDetector
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartJetLaw
import OptimalConvergenceRates.AverageCase.UpperBounds.TailNormalizationGeometry

/-!
# Linear growth bounds for frozen chart Hessians

Compactness on the unit Bombieri--Weyl ball, together with coefficient-linearity, gives a
global linear bound for chart Hessians on the closed outer chart ball.  The eigenvalues of the
coordinate matrix inherit the same polynomial-growth control.
-/

open Finset Matrix Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

theorem exists_uniform_chartHessian_norm_le_bwNorm (sign : ℝ) (d D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Form (d + 1) D) (u : Fin d → ℝ),
      u ∈ innerChartOuterBall d →
        ‖chartHessian sign G u‖ ≤ K * G.bwNorm := by
  let S : Set (Form (d + 1) D × (Fin d → ℝ)) :=
    formBWClosedBall (d + 1) D 1 ×ˢ innerChartOuterBall d
  have hS : IsCompact S :=
    (formBWClosedBall_isCompact (d + 1) D 1).prod (innerChartOuterBall_isCompact d)
  have hcontinuous : Continuous
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ ‖chartHessian sign p.1 p.2‖) :=
    continuous_norm.comp (continuous_chartHessian sign)
  obtain ⟨C, hC⟩ := bddAbove_def.mp
    (hS.bddAbove_image hcontinuous.continuousOn)
  let K := max C 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro G u hu
  by_cases hzero : G.bwNorm = 0
  · have hG : G = 0 := Form.eq_zero_of_bwNorm_eq_zero hzero
    subst G
    simp [hzero, chartHessian_zero_form]
  · have hR : 0 < G.bwNorm := lt_of_le_of_ne (Form.bwNorm_nonneg G) (Ne.symm hzero)
    have hnormalized : G.bwNormalize.bwNorm ≤ 1 :=
      (Form.bwNorm_bwNormalize_of_pos G hR).le
    have hbound : ‖chartHessian sign G.bwNormalize u‖ ≤ C := by
      exact hC _ ⟨(G.bwNormalize, u), ⟨hnormalized, hu⟩, rfl⟩
    have hboundK : ‖chartHessian sign G.bwNormalize u‖ ≤ K := by
      dsimp [K]
      linarith [le_max_left C 0]
    conv_lhs => rw [← Form.bwNorm_smul_bwNormalize G hR]
    rw [chartHessian_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hboundK hR.le

theorem bwNorm_chartRotatedForm {d D : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (z : StandardCoeff (d + 1) D) :
    (chartRotatedForm hsign u z).bwNorm = ‖z‖ := by
  unfold chartRotatedForm
  rw [bwNorm_standardToForm]
  exact (coefficientRotation (D := D) (stereographicRotation hsign u)).norm_map z

theorem norm_removePoleValue_le_two_mul {d D : ℕ}
    (z : StandardCoeff (d + 1) D) :
    ‖removePoleValue z‖ ≤ 2 * ‖z‖ := by
  have hcoord : |z (poleValueIndex d D)| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (poleValueIndex d D)
  calc
    ‖removePoleValue z‖
        ≤ ‖z‖ + ‖z (poleValueIndex d D) • poleValueBasis d D‖ :=
      norm_sub_le _ _
    _ = ‖z‖ + |z (poleValueIndex d D)| := by
      rw [norm_smul, Real.norm_eq_abs]
      simp [poleValueBasis]
    _ ≤ ‖z‖ + ‖z‖ := add_le_add le_rfl hcoord
    _ = 2 * ‖z‖ := by ring

/-- Every eigenvalue of the coordinate matrix of an endomorphism is bounded by `d` times
the continuous-operator norm when that matrix is Hermitian. -/
theorem abs_chartHessianMatrix_eigenvalue_le {d D : ℕ} (hd : 0 < d)
    (sign : ℝ) (G : Form (d + 1) D) (u : Fin d → ℝ) (i : Fin d) :
    |(chartHessianMatrix_isHermitian sign G u).eigenvalues i| ≤
      (d : ℝ) * ‖chartHessian sign G u‖ := by
  let hM := chartHessianMatrix_isHermitian sign G u
  let v : Fin d → ℝ := ⇑(hM.eigenvectorBasis i)
  have hvunit : euclideanNorm v = 1 := by
    rw [← norm_toLp_eq_euclideanNorm]
    exact hM.eigenvectorBasis.orthonormal.1 i
  have heigen := hM.mulVec_eigenvectorBasis i
  rw [chartHessianMatrix_mulVec] at heigen
  have hnorm := congrArg euclideanNorm heigen
  have heq : euclideanNorm (chartHessian sign G u v) =
      |hM.eigenvalues i| := by
    rw [hnorm]
    change euclideanNorm (fun j ↦ hM.eigenvalues i * v j) = _
    rw [euclideanNorm_const_mul, hvunit, mul_one]
  rw [← heq]
  calc
    euclideanNorm (chartHessian sign G u v)
        ≤ (d : ℝ) * ‖chartHessian sign G u v‖ :=
      euclideanNorm_le_card_mul_norm hd _
    _ ≤ (d : ℝ) * (‖chartHessian sign G u‖ * ‖v‖) := by
      gcongr
      exact (chartHessian sign G u).le_opNorm v
    _ ≤ (d : ℝ) * ‖chartHessian sign G u‖ := by
      have hv : ‖v‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hvunit
      calc
        (d : ℝ) * (‖chartHessian sign G u‖ * ‖v‖)
            ≤ (d : ℝ) * (‖chartHessian sign G u‖ * 1) := by gcongr
        _ = (d : ℝ) * ‖chartHessian sign G u‖ := by ring

theorem abs_frozen_chartHessianMatrix_eigenvalue_le
    {d D : ℕ} (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {K : ℝ}
    (hK : ∀ (G : Form (d + 1) D) (u : Fin d → ℝ),
      u ∈ innerChartOuterBall d → ‖chartHessian sign G u‖ ≤ K * G.bwNorm)
    (u : Fin d → ℝ) (hu : u ∈ innerChartOuterBall d)
    (z : StandardCoeff (d + 1) D) (i : Fin d) :
    |(chartHessianMatrix_isHermitian sign
        (chartRotatedForm hsign u (removePoleValue z)) u).eigenvalues i| ≤
      (d : ℝ) * K * ‖removePoleValue z‖ := by
  calc
    |(chartHessianMatrix_isHermitian sign
        (chartRotatedForm hsign u (removePoleValue z)) u).eigenvalues i|
        ≤ (d : ℝ) *
          ‖chartHessian sign (chartRotatedForm hsign u (removePoleValue z)) u‖ :=
      abs_chartHessianMatrix_eigenvalue_le hd sign _ u i
    _ ≤ (d : ℝ) *
          (K * (chartRotatedForm hsign u (removePoleValue z)).bwNorm) := by
      gcongr
      exact hK _ u hu
    _ = (d : ℝ) * K * ‖removePoleValue z‖ := by
      rw [bwNorm_chartRotatedForm]
      ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
