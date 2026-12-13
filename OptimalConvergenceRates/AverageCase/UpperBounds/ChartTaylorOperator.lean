import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorQuadratic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Matrix-valued integral Taylor coefficient

The scalar Taylor remainder is represented by the quadratic form of the Bochner integral of the
chart Hessian. This is the positive-definite matrix function to which the later scalar triangular
factorization is applied.
-/

open Finset Matrix Set MeasureTheory
open scoped BigOperators Interval

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- The Euclidean coordinate dot product with a fixed right argument, as a continuous linear map. -/
def dotRightCLM {d : ℕ} (z : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i, z i • ContinuousLinearMap.proj i

@[simp]
theorem dotRightCLM_apply {d : ℕ} (z x : Fin d → ℝ) :
    dotRightCLM z x = dot x z := by
  simp [dotRightCLM, dot, mul_comm]

/-- The Hessian-valued integrand in the second-order Taylor coefficient. -/
def chartTaylorOperatorIntegrand {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) (s : ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (1 - s) • chartHessian sign G (u + s • z)

/-- The matrix-free integral Taylor coefficient. -/
def chartTaylorOperator {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∫ s in Icc (0 : ℝ) 1, chartTaylorOperatorIntegrand sign G u z s

theorem continuous_chartTaylorOperatorIntegrand {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    Continuous (chartTaylorOperatorIntegrand sign G u z) := by
  unfold chartTaylorOperatorIntegrand
  have hline : Continuous (fun s : ℝ ↦ u + s • z) := by fun_prop
  have hHessian : Continuous (fun s ↦ chartHessian sign G (u + s • z)) :=
    (continuous_chartHessian sign).comp (continuous_const.prodMk hline)
  exact (continuous_const.sub continuous_id).smul hHessian

theorem integrableOn_chartTaylorOperatorIntegrand {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    IntegrableOn (chartTaylorOperatorIntegrand sign G u z) (Icc (0 : ℝ) 1) :=
  (continuous_chartTaylorOperatorIntegrand sign G u z).continuousOn.integrableOn_compact
    isCompact_Icc

theorem chartTaylorOperator_apply {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z w : Fin d → ℝ) :
    chartTaylorOperator sign G u z w =
      ∫ s in Icc (0 : ℝ) 1,
        (1 - s) • chartHessian sign G (u + s • z) w := by
  unfold chartTaylorOperator
  rw [ContinuousLinearMap.integral_apply
    (integrableOn_chartTaylorOperatorIntegrand sign G u z) w]
  rfl

theorem dot_chartTaylorOperator_self {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    dot (chartTaylorOperator sign G u z z) z =
      chartTaylorQuadratic sign G u z := by
  rw [chartTaylorOperator_apply]
  have hint : IntegrableOn
      (fun s : ℝ ↦ (1 - s) • chartHessian sign G (u + s • z) z)
      (Icc (0 : ℝ) 1) := by
    have hcont : Continuous
        (fun s : ℝ ↦ (1 - s) • chartHessian sign G (u + s • z) z) := by
      have hop := continuous_chartTaylorOperatorIntegrand sign G u z
      exact hop.clm_apply continuous_const
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  rw [← dotRightCLM_apply z]
  rw [← (dotRightCLM z).integral_comp_comm hint]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _hs
  simp [chartTaylorQuadratic, dotRightCLM_apply, smul_eq_mul]

/-- Coordinate matrix of the integral Taylor operator. -/
def chartTaylorMatrix {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (chartTaylorOperator sign G u z).toLinearMap

@[simp]
theorem chartTaylorMatrix_mulVec {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z w : Fin d → ℝ) :
    (chartTaylorMatrix sign G u z).mulVec w =
      chartTaylorOperator sign G u z w := by
  exact LinearMap.toMatrix'_mulVec _ _

theorem dot_chartTaylorMatrix_mulVec_self {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    dot ((chartTaylorMatrix sign G u z).mulVec z) z =
      chartTaylorQuadratic sign G u z := by
  rw [chartTaylorMatrix_mulVec, dot_chartTaylorOperator_self]

/-- Exact local Taylor expansion in the coordinate matrix representation. -/
theorem chartEvaluation_sub_eq_dot_chartTaylorMatrix_of_localMinimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u z : Fin d → ℝ)
    (hu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      dot ((chartTaylorMatrix sign G u z).mulVec z) z := by
  rw [chartEvaluation_sub_eq_chartTaylorQuadratic_of_localMinimizer hsign G u z hu,
    dot_chartTaylorMatrix_mulVec_self]



@[simp]
theorem chartTaylorMatrix_apply {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) (i j : Fin d) :
    chartTaylorMatrix sign G u z i j =
      chartTaylorOperator sign G u z (Pi.single j 1) i := by
  simp [chartTaylorMatrix, LinearMap.toMatrix'_apply]

theorem integral_one_sub_Icc :
    ∫ s in Icc (0 : ℝ) 1, (1 - s) = (1 / 2 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - x) x := by
    convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
    · funext y
      simp [id]
    · simp [id]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _hx ↦ hderiv x)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h ⊢
  exact h

theorem dot_chartTaylorOperator {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z v w : Fin d → ℝ) :
    dot (chartTaylorOperator sign G u z v) w =
      ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * dot (chartHessian sign G (u + s • z) v) w := by
  rw [chartTaylorOperator_apply]
  have hint : IntegrableOn
      (fun s : ℝ ↦ (1 - s) • chartHessian sign G (u + s • z) v)
      (Icc (0 : ℝ) 1) := by
    have hcont : Continuous
        (fun s : ℝ ↦ (1 - s) • chartHessian sign G (u + s • z) v) := by
      exact (continuous_chartTaylorOperatorIntegrand sign G u z).clm_apply continuous_const
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  rw [← dotRightCLM_apply w]
  rw [← (dotRightCLM w).integral_comp_comm hint]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _hs
  simp [dotRightCLM_apply, smul_eq_mul]

theorem chartTaylorOperator_isSymmetric {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z v w : Fin d → ℝ) :
    dot (chartTaylorOperator sign G u z v) w =
      dot (chartTaylorOperator sign G u z w) v := by
  rw [dot_chartTaylorOperator, dot_chartTaylorOperator]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _hs
  change (1 - s) * dot (chartHessian sign G (u + s • z) v) w =
    (1 - s) * dot (chartHessian sign G (u + s • z) w) v
  rw [chartHessian_apply_comm sign G (u + s • z) v w]

theorem chartTaylorMatrix_isHermitian {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    (chartTaylorMatrix sign G u z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [chartTaylorMatrix_apply, starRingEnd_apply, star_id_of_comm]
  have h := chartTaylorOperator_isSymmetric sign G u z
    (Pi.single i 1) (Pi.single j 1)
  unfold dot at h
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
  · simpa using h
  · intro b _ hbj
    simp [Pi.single_apply, Ne.symm hbj]
  · simp
  · intro b _ hbi
    simp [Pi.single_apply, Ne.symm hbi]
  · simp



theorem chartTaylorQuadratic_lower_of_hessian_lower {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) (a : ℝ)
    (hessianLower : ∀ s ∈ Icc (0 : ℝ) 1,
      a * euclideanNorm z ^ 2 ≤
        dot (chartHessian sign G (u + s • z) z) z) :
    (a / 2) * euclideanNorm z ^ 2 ≤ chartTaylorQuadratic sign G u z := by
  have hlowerIntegrable : IntegrableOn
      (fun s : ℝ ↦ (1 - s) * (a * euclideanNorm z ^ 2))
      (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).mul continuous_const
      |>.continuousOn.integrableOn_compact isCompact_Icc
  have hupperIntegrable : IntegrableOn
      (fun s : ℝ ↦
        (1 - s) * dot (chartHessian sign G (u + s • z) z) z)
      (Icc (0 : ℝ) 1) := by
    have hcont : Continuous
        (fun s : ℝ ↦
          (1 - s) * dot (chartHessian sign G (u + s • z) z) z) := by
      have hline : Continuous (fun s : ℝ ↦ u + s • z) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hH : Continuous (fun s ↦ chartHessian sign G (u + s • z) z) :=
        ((continuous_chartHessian sign).comp
          (continuous_const.prodMk hline)).clm_apply continuous_const
      unfold dot
      have hdot : Continuous
          (fun s ↦ dot (chartHessian sign G (u + s • z) z) z) :=
        continuous_finsetSum Finset.univ fun i _hi ↦
          ((continuous_apply i).comp hH).mul continuous_const
      exact (continuous_const.sub continuous_id).mul hdot
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hmono : (∫ s in Icc (0 : ℝ) 1,
      (1 - s) * (a * euclideanNorm z ^ 2)) ≤
      ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * dot (chartHessian sign G (u + s • z) z) z := by
    apply setIntegral_mono_on hlowerIntegrable hupperIntegrable measurableSet_Icc
    intro s hs
    exact mul_le_mul_of_nonneg_left (hessianLower s hs) (sub_nonneg.mpr hs.2)
  rw [chartTaylorQuadratic]
  calc
    (a / 2) * euclideanNorm z ^ 2 =
        (∫ s in Icc (0 : ℝ) 1, (1 - s)) * (a * euclideanNorm z ^ 2) := by
      rw [integral_one_sub_Icc]
      ring
    _ = ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * (a * euclideanNorm z ^ 2) := by
      rw [MeasureTheory.integral_mul_const]
    _ ≤ _ := hmono



/-- Integrating a uniform Hessian lower bound gives the same lower bound with the expected
unit-interval factor one half. -/
theorem dot_chartTaylorOperator_self_lower_of_hessian_lower {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z w : Fin d → ℝ) (a : ℝ)
    (hessianLower : ∀ s ∈ Icc (0 : ℝ) 1,
      a * euclideanNorm w ^ 2 ≤
        dot (chartHessian sign G (u + s • z) w) w) :
    (a / 2) * euclideanNorm w ^ 2 ≤
      dot (chartTaylorOperator sign G u z w) w := by
  have hlowerIntegrable : IntegrableOn
      (fun s : ℝ ↦ (1 - s) * (a * euclideanNorm w ^ 2))
      (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).mul continuous_const
      |>.continuousOn.integrableOn_compact isCompact_Icc
  have hupperIntegrable : IntegrableOn
      (fun s : ℝ ↦
        (1 - s) * dot (chartHessian sign G (u + s • z) w) w)
      (Icc (0 : ℝ) 1) := by
    have hline : Continuous (fun s : ℝ ↦ u + s • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hH : Continuous (fun s ↦ chartHessian sign G (u + s • z) w) :=
      ((continuous_chartHessian sign).comp
        (continuous_const.prodMk hline)).clm_apply continuous_const
    have hdot : Continuous
        (fun s : ℝ ↦ dot (chartHessian sign G (u + s • z) w) w) := by
      unfold dot
      exact continuous_finsetSum Finset.univ fun i _hi ↦
        ((continuous_apply i).comp hH).mul continuous_const
    exact ((continuous_const.sub continuous_id).mul hdot).continuousOn
      |>.integrableOn_compact isCompact_Icc
  rw [dot_chartTaylorOperator]
  calc
    (a / 2) * euclideanNorm w ^ 2 =
        (∫ s in Icc (0 : ℝ) 1, (1 - s)) * (a * euclideanNorm w ^ 2) := by
      rw [integral_one_sub_Icc]
      ring
    _ = ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * (a * euclideanNorm w ^ 2) := by
      rw [MeasureTheory.integral_mul_const]
    _ ≤ ∫ s in Icc (0 : ℝ) 1,
        (1 - s) * dot (chartHessian sign G (u + s • z) w) w := by
      apply setIntegral_mono_on hlowerIntegrable hupperIntegrable measurableSet_Icc
      intro s hs
      exact mul_le_mul_of_nonneg_left (hessianLower s hs) (sub_nonneg.mpr hs.2)

/-- A uniformly coercive Hessian along the Taylor segment gives a positive-definite Taylor
matrix. -/
theorem chartTaylorMatrix_posDef_of_hessian_lower {d D : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u z : Fin d → ℝ) (a : ℝ) (ha : 0 < a)
    (hessianLower : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : Fin d → ℝ,
      a * euclideanNorm w ^ 2 ≤
        dot (chartHessian sign G (u + s • z) w) w) :
    (chartTaylorMatrix sign G u z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (chartTaylorMatrix_isHermitian sign G u z)
  intro w hw
  have hnormne : euclideanNorm w ≠ 0 := fun hzero ↦
    hw ((euclideanNorm_eq_zero_iff w).mp hzero)
  have hnormpos : 0 < euclideanNorm w :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnormne)
  have hstrict : 0 < (a / 2) * euclideanNorm w ^ 2 :=
    mul_pos (div_pos ha (by norm_num)) (sq_pos_of_pos hnormpos)
  have hlower := dot_chartTaylorOperator_self_lower_of_hessian_lower
    sign G u z w a (fun s hs ↦ hessianLower s hs w)
  have hquad : 0 < dot ((chartTaylorMatrix sign G u z).mulVec w) w := by
    rw [chartTaylorMatrix_mulVec]
    exact hstrict.trans_le hlower
  simpa [dot, dotProduct, mul_comm] using hquad


end OptimalConvergenceRates.AverageCase.UpperBounds
