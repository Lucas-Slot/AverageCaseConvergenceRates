import Mathlib.Analysis.Calculus.MeanValue
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetectorMeasurable
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCritical

/-!
# The concrete two-chart Kostlan detector

This module fixes every geometric function in the detector interface to the actual
stereographic chart gradient, derivative determinant, and least stretch.  The remaining
fields are precisely the probabilistic regularity and weighted Gaussian-integral estimates.
-/

open MeasureTheory
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- A nondegenerate small chart-Hessian critical point supplies the complete local `C¹`
witness required by the regular-zero detector. -/
def regularZeroC1Witness_chart {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (eps : ℝ) (u : Fin d → ℝ)
    (hu : euclideanNorm u ≤ 1)
    (hroot : chartGradient sign G u = 0)
    (hdet : LinearMap.det (chartHessian sign G u).toLinearMap ≠ 0)
    (hsmall : chartMinStretch sign G u ≤ 4 * eps) :
    RegularZeroC1Witness (chartGradient sign G) (chartJacobian sign G)
      (chartMinStretch sign G) eps where
  center := u
  derivative := chartHessian sign G u
  center_inner := hu
  isRoot := hroot
  det_ne_zero := hdet
  jacobian_center := rfl
  small_stretch := hsmall
  jacobian_continuousAt := by
    exact ((continuous_chartJacobian sign).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  minStretch_continuousAt := by
    exact ((continuous_chartMinStretch sign).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  hasFDerivAt := hasFDerivAt_chartGradient sign G u

/-- Every critical point in both closed inner chart balls has nonsingular chart Hessian. -/
def HasRegularInnerChartCriticalPoints {d D : ℕ} (G : Form (d + 1) D) : Prop :=
  (∀ u : Fin d → ℝ, euclideanNorm u ≤ 1 → chartGradient 1 G u = 0 →
    LinearMap.det (chartHessian 1 G u).toLinearMap ≠ 0) ∧
  (∀ u : Fin d → ℝ, euclideanNorm u ≤ 1 → chartGradient (-1) G u = 0 →
    LinearMap.det (chartHessian (-1) G u).toLinearMap ≠ 0)

/-- A closed Bombieri--Weyl coefficient ball, represented through standard coordinates. -/
def formBWClosedBall (n D : ℕ) (M : ℝ) : Set (Form n D) :=
  {G | G.bwNorm ≤ M}

theorem formBWClosedBall_isCompact (n D : ℕ) (M : ℝ) :
    IsCompact (formBWClosedBall n D M) := by
  rw [show formBWClosedBall n D M =
      standardToForm '' Metric.closedBall (0 : StandardCoeff n D) M by
    ext G
    constructor
    · intro hG
      refine ⟨formToStandard G, ?_, standardToForm_formToStandard G⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖formToStandard G‖ =
            (standardToForm (formToStandard G)).bwNorm :=
          (bwNorm_standardToForm (formToStandard G)).symm
        _ = G.bwNorm := by rw [standardToForm_formToStandard]
        _ ≤ M := hG
    · rintro ⟨z, hz, rfl⟩
      change (standardToForm z).bwNorm ≤ M
      rw [bwNorm_standardToForm]
      simpa [Metric.mem_closedBall, dist_zero_right] using hz]
  exact (isCompact_closedBall (0 : StandardCoeff n D) M).image
    continuous_standardToForm

/-- A fixed compact convex chart-coordinate ball containing the inner ball and its grids. -/
def innerChartOuterBall (d : ℕ) : Set (Fin d → ℝ) :=
  Metric.closedBall 0 2

theorem innerChartOuterBall_isCompact (d : ℕ) : IsCompact (innerChartOuterBall d) :=
  isCompact_closedBall 0 2

theorem innerChartOuterBall_isConvex (d : ℕ) : Convex ℝ (innerChartOuterBall d) :=
  convex_closedBall 0 2

/-- On every bounded coefficient ball, the chart gradient and chart Hessian have a common
Lipschitz constant on a fixed outer coordinate ball. -/
theorem exists_uniform_chartJet_lipschitz (sign : ℝ) (d D : ℕ) (M : ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ G : Form (d + 1) D, G.bwNorm ≤ M →
        ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
          ‖chartGradient sign G v - chartGradient sign G u‖ ≤ L * ‖v - u‖ ∧
          ‖chartHessian sign G v - chartHessian sign G u‖ ≤ L * ‖v - u‖ := by
  let K : Set (Form (d + 1) D × (Fin d → ℝ)) :=
    formBWClosedBall (d + 1) D M ×ˢ innerChartOuterBall d
  have hK : IsCompact K :=
    (formBWClosedBall_isCompact (d + 1) D M).prod (innerChartOuterBall_isCompact d)
  have hHessianNorm : Continuous
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦ ‖chartHessian sign p.1 p.2‖) :=
    continuous_norm.comp (continuous_chartHessian sign)
  have hThirdNorm : Continuous
      (fun p : Form (d + 1) D × (Fin d → ℝ) ↦
        ‖chartThirdDerivative sign p.1 p.2‖) :=
    continuous_norm.comp (continuous_chartThirdDerivative sign)
  obtain ⟨C₁, hC₁⟩ :=
    bddAbove_def.mp (hK.bddAbove_image hHessianNorm.continuousOn)
  obtain ⟨C₂, hC₂⟩ :=
    bddAbove_def.mp (hK.bddAbove_image hThirdNorm.continuousOn)
  let L := max (max C₁ C₂) 0 + 1
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro G hG u hu v hv
  have hC₁L : C₁ ≤ L := by
    dsimp [L]
    linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) 0]
  have hC₂L : C₂ ≤ L := by
    dsimp [L]
    linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) 0]
  have hHessianBound (x : Fin d → ℝ) (hx : x ∈ innerChartOuterBall d) :
      ‖chartHessian sign G x‖ ≤ L := by
    exact (hC₁ _ ⟨(G, x), ⟨hG, hx⟩, rfl⟩).trans hC₁L
  have hThirdBound (x : Fin d → ℝ) (hx : x ∈ innerChartOuterBall d) :
      ‖chartThirdDerivative sign G x‖ ≤ L := by
    exact (hC₂ _ ⟨(G, x), ⟨hG, hx⟩, rfl⟩).trans hC₂L
  constructor
  · exact (innerChartOuterBall_isConvex d).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _hx ↦ (hasFDerivAt_chartGradient sign G x).hasFDerivWithinAt)
      hHessianBound hu hv
  · exact (innerChartOuterBall_isConvex d).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _hx ↦ (hasFDerivAt_chartHessian sign G x).hasFDerivWithinAt)
      hThirdBound hu hv

/-- The closed unit ball in chart coordinates used by the two-chart detector. -/
def innerChartBall (d : ℕ) : Set (Fin d → ℝ) :=
  {u | euclideanNorm u ≤ 1}

theorem norm_le_one_of_euclideanNorm_le_one {d : ℕ} {u : Fin d → ℝ}
    (hu : euclideanNorm u ≤ 1) : ‖u‖ ≤ 1 := by
  have hsum_nonneg : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ i, u i ^ 2) := Real.sqrt_nonneg _
  have hsqrt_sq : (Real.sqrt (∑ i, u i ^ 2)) ^ 2 = ∑ i, u i ^ 2 := by
    rw [Real.sq_sqrt hsum_nonneg]
  have hsum_le : ∑ i, u i ^ 2 ≤ 1 := by
    unfold euclideanNorm at hu
    nlinarith
  rw [Pi.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _hi
  change ‖u i‖ ≤ 1
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, one_pow]
  exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j))
    (Finset.mem_univ i)).trans hsum_le

theorem innerChartBall_isClosed (d : ℕ) : IsClosed (innerChartBall d) :=
  isClosed_le continuous_euclideanNorm continuous_const

theorem innerChartBall_isBounded (d : ℕ) :
    Bornology.IsBounded (innerChartBall d) := by
  rw [Metric.isBounded_iff_subset_ball (0 : Fin d → ℝ)]
  refine ⟨2, ?_⟩
  intro u hu
  have hunorm := norm_le_one_of_euclideanNorm_le_one
    (show euclideanNorm u ≤ 1 from hu)
  rw [Metric.mem_ball, dist_zero_right]
  linarith

theorem innerChartBall_isCompact (d : ℕ) : IsCompact (innerChartBall d) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨innerChartBall_isClosed d, innerChartBall_isBounded d⟩

/-- Coordinate indices for the mesh-`1 / m` grid on the cube `[-1, 1]^d`. -/
abbrev innerChartGridIndex (d m : ℕ) := Fin d → Fin (2 * m + 1)

/-- A point of the mesh-`1 / m` grid on the cube `[-1, 1]^d`. -/
def innerChartGridPoint (m : ℕ) (k : innerChartGridIndex d m) : Fin d → ℝ :=
  fun i ↦ (k i : ℝ) / m - 1

@[simp]
theorem card_innerChartGridIndex (d m : ℕ) :
    Fintype.card (innerChartGridIndex d m) = (2 * m + 1) ^ d := by
  simp [innerChartGridIndex]

/-- Every point of the Euclidean unit ball is within sup-norm `1 / m` of the explicit grid. -/
theorem exists_innerChartGridPoint_norm_sub_le {d m : ℕ} (hm : 0 < m)
    (u : Fin d → ℝ) (hu : euclideanNorm u ≤ 1) :
    ∃ k : innerChartGridIndex d m,
      ‖u - innerChartGridPoint m k‖ ≤ (m : ℝ)⁻¹ := by
  have hnorm : ‖u‖ ≤ 1 := norm_le_one_of_euclideanNorm_le_one hu
  have hcoord (i : Fin d) : |u i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    calc
      ‖u i‖ ≤ ‖u‖ := by
        rw [Pi.norm_def]
        exact_mod_cast Finset.le_sup (f := fun j ↦ ‖u j‖₊) (Finset.mem_univ i)
      _ ≤ 1 := hnorm
  have hxnonneg (i : Fin d) : 0 ≤ (m : ℝ) * (u i + 1) := by
    have hui : -1 ≤ u i := (abs_le.mp (hcoord i)).1
    exact mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hxupper (i : Fin d) : (m : ℝ) * (u i + 1) ≤ (2 * m : ℕ) := by
    have hui : u i ≤ 1 := (abs_le.mp (hcoord i)).2
    norm_num at *
    nlinarith
  let k : innerChartGridIndex d m := fun i ↦
    ⟨⌊(m : ℝ) * (u i + 1)⌋₊, Nat.lt_succ_iff.mpr (Nat.floor_le_of_le (hxupper i))⟩
  refine ⟨k, ?_⟩
  rw [show (m : ℝ)⁻¹ = (↑((m : NNReal)⁻¹) : ℝ) by simp]
  simp_rw [Pi.norm_def, NNReal.coe_le_coe, Finset.sup_le_iff, ← NNReal.coe_le_coe]
  intro i _hi
  change ‖u i - innerChartGridPoint m k i‖ ≤ (m : ℝ)⁻¹
  rw [Real.norm_eq_abs]
  have hfloor :
      |(m : ℝ) * (u i + 1) - (⌊(m : ℝ) * (u i + 1)⌋₊ : ℕ)| ≤ 1 :=
    Nat.abs_sub_floor_le (hxnonneg i)
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  change |u i - ((⌊(m : ℝ) * (u i + 1)⌋₊ : ℝ) / m - 1)| ≤ (m : ℝ)⁻¹
  rw [show u i - ((⌊(m : ℝ) * (u i + 1)⌋₊ : ℝ) / m - 1) =
      ((m : ℝ) * (u i + 1) - (⌊(m : ℝ) * (u i + 1)⌋₊ : ℝ)) / m by
    field_simp
    ring]
  rw [abs_div, abs_of_pos hmreal, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hfloor hmreal.le

theorem euclideanNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    euclideanNorm x = 0 ↔ x = 0 := by
  rw [← norm_toLp_eq_euclideanNorm]
  simp

/-- A singular continuous endomorphism has a Euclidean-unit vector in its kernel. -/
theorem exists_euclideanUnit_ker_of_det_eq_zero {d : ℕ}
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hdet : LinearMap.det A.toLinearMap = 0) :
    ∃ w : Fin d → ℝ, euclideanNorm w = 1 ∧ A w = 0 := by
  obtain ⟨w, hw⟩ :=
    Submodule.nonzero_mem_of_bot_lt (LinearMap.bot_lt_ker_of_det_eq_zero hdet)
  have hwne : (w : Fin d → ℝ) ≠ 0 := by
    intro hwzero
    apply hw
    apply Subtype.ext
    exact hwzero
  have hnormne : euclideanNorm (w : Fin d → ℝ) ≠ 0 := by
    intro hnorm
    exact hwne ((euclideanNorm_eq_zero_iff _).mp hnorm)
  have hnormnonneg : 0 ≤ euclideanNorm (w : Fin d → ℝ) := Real.sqrt_nonneg _
  let v : Fin d → ℝ := (euclideanNorm (w : Fin d → ℝ))⁻¹ • (w : Fin d → ℝ)
  refine ⟨v, ?_, ?_⟩
  · rw [show v = fun i ↦ (euclideanNorm (w : Fin d → ℝ))⁻¹ *
        (w : Fin d → ℝ) i by rfl,
      euclideanNorm_const_mul,
      abs_of_nonneg (inv_nonneg.mpr hnormnonneg), inv_mul_cancel₀ hnormne]
  · dsimp [v]
    rw [map_smul, show A (w : Fin d → ℝ) = 0 from w.property, smul_zero]

/-- Moving away from a singular chart Hessian can increase the least Euclidean stretch by at
most `d` times the supremum-norm operator displacement. -/
theorem chartMinStretch_le_card_mul_norm_sub_of_det_eq_zero {d D : ℕ}
    (hd : 0 < d) (sign : ℝ) (G : Form (d + 1) D) (u v : Fin d → ℝ)
    (hdet : LinearMap.det (chartHessian sign G u).toLinearMap = 0) :
    chartMinStretch sign G v ≤
      (d : ℝ) * ‖chartHessian sign G v - chartHessian sign G u‖ := by
  obtain ⟨w, hwunit, hwker⟩ :=
    exists_euclideanUnit_ker_of_det_eq_zero (chartHessian sign G u) hdet
  have hwsup : ‖w‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hwunit
  have hopen := (chartHessian sign G v - chartHessian sign G u).le_opNorm w
  calc
    chartMinStretch sign G v
        ≤ euclideanNorm (chartHessian sign G v w) :=
      chartMinStretch_le_apply sign G v w hwunit
    _ = euclideanNorm
        ((chartHessian sign G v - chartHessian sign G u) w) := by
      rw [sub_apply, hwker, sub_zero]
    _ ≤ (d : ℝ) *
        ‖(chartHessian sign G v - chartHessian sign G u) w‖ :=
      euclideanNorm_le_card_mul_norm hd _
    _ ≤ (d : ℝ) *
        (‖chartHessian sign G v - chartHessian sign G u‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left hopen (Nat.cast_nonneg d)
    _ ≤ (d : ℝ) * ‖chartHessian sign G v - chartHessian sign G u‖ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
      exact mul_le_of_le_one_right (norm_nonneg _) hwsup

theorem innerChartBall_subset_outerBall (d : ℕ) :
    innerChartBall d ⊆ innerChartOuterBall d := by
  intro u hu
  rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)

theorem innerChartGridPoint_mem_outerBall_of_near {d m : ℕ} (hm : 0 < m)
    (u : Fin d → ℝ) (hu : euclideanNorm u ≤ 1) (k : innerChartGridIndex d m)
    (hnear : ‖u - innerChartGridPoint m k‖ ≤ (m : ℝ)⁻¹) :
    innerChartGridPoint m k ∈ innerChartOuterBall d := by
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hminv : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmone
  rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
  calc
    ‖innerChartGridPoint m k‖
        ≤ ‖innerChartGridPoint m k - u‖ + ‖u‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (innerChartGridPoint m k - u) u
    _ = ‖u - innerChartGridPoint m k‖ + ‖u‖ := by rw [norm_sub_rev]
    _ ≤ 1 + 1 := add_le_add (hnear.trans hminv)
      (norm_le_one_of_euclideanNorm_le_one hu)
    _ = 2 := by norm_num

/-- At one grid point, both the chart gradient and least Hessian stretch are small. -/
def chartGridApproxEventAt (sign : ℝ) (d D m : ℕ)
    (k : innerChartGridIndex d m) (r : ℝ) : Set (Form (d + 1) D) :=
  {G | euclideanNorm (chartGradient sign G (innerChartGridPoint m k)) ≤ r ∧
    chartMinStretch sign G (innerChartGridPoint m k) ≤ r}

theorem chartGridApproxEventAt_isClosed (sign : ℝ) (d D m : ℕ)
    (k : innerChartGridIndex d m) (r : ℝ) :
    IsClosed (chartGridApproxEventAt sign d D m k r) := by
  have hpair : Continuous
      (fun G : Form (d + 1) D ↦ (G, innerChartGridPoint m k)) :=
    continuous_id.prodMk continuous_const
  exact (isClosed_le
      (continuous_euclideanNorm.comp ((continuous_chartGradient sign).comp hpair))
      continuous_const).inter
    (isClosed_le ((continuous_chartMinStretch sign).comp hpair) continuous_const)

/-- The finite grid union used to cover the bounded degenerate-critical-point event. -/
def boundedDegenerateInnerChartGridEvent (sign : ℝ) (d D : ℕ)
    (M L : ℝ) (m : ℕ) : Set (Form (d + 1) D) :=
  {G | G.bwNorm ≤ M} ∩
    ⋃ k : innerChartGridIndex d m,
      chartGridApproxEventAt sign d D m k ((d : ℝ) * L * (m : ℝ)⁻¹)

theorem boundedDegenerateInnerChartGridEvent_isClosed (sign : ℝ) (d D : ℕ)
    (M L : ℝ) (m : ℕ) :
    IsClosed (boundedDegenerateInnerChartGridEvent sign d D M L m) := by
  exact (isClosed_le Form.continuous_bwNorm continuous_const).inter
    (isClosed_iUnion_of_finite fun k ↦ chartGridApproxEventAt_isClosed sign d D m k _)

theorem measurableSet_boundedDegenerateInnerChartGridEvent
    (sign : ℝ) (d D : ℕ) (M L : ℝ) (m : ℕ) :
    MeasurableSet (boundedDegenerateInnerChartGridEvent sign d D M L m) :=
  (boundedDegenerateInnerChartGridEvent_isClosed sign d D M L m).measurableSet

/-- Critical points with singular chart Hessian, retaining the compact chart witness. -/
def degenerateInnerChartIncidence (sign : ℝ) (d D : ℕ) :
    Set (Form (d + 1) D × innerChartBall d) :=
  {p | chartGradient sign p.1 p.2.1 = 0 ∧
    LinearMap.det (chartHessian sign p.1 p.2.1).toLinearMap = 0}

/-- Forms with a degenerate critical point in the closed inner ball of one chart. -/
def degenerateInnerChartEvent (sign : ℝ) (d D : ℕ) : Set (Form (d + 1) D) :=
  {G | ∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ chartGradient sign G u = 0 ∧
    LinearMap.det (chartHessian sign G u).toLinearMap = 0}

/-- The one-chart degeneracy event truncated to a bounded coefficient ball. -/
def boundedDegenerateInnerChartEvent (sign : ℝ) (d D : ℕ) (M : ℝ) :
    Set (Form (d + 1) D) :=
  degenerateInnerChartEvent sign d D ∩ {G | G.bwNorm ≤ M}

theorem degenerateInnerChartIncidence_isClosed (sign : ℝ) (d D : ℕ) :
    IsClosed (degenerateInnerChartIncidence sign d D) := by
  have hpair : Continuous
      (fun p : Form (d + 1) D × innerChartBall d ↦ (p.1, p.2.1)) := by
    fun_prop
  have hgrad := (continuous_chartGradient sign).comp hpair
  have hhess := (continuous_chartHessian sign).comp hpair
  have hdet := ContinuousLinearMap.continuous_det.comp hhess
  exact (isClosed_eq hgrad continuous_const).inter
    (isClosed_eq hdet continuous_const)

theorem degenerateInnerChartEvent_isClosed (sign : ℝ) (d D : ℕ) :
    IsClosed (degenerateInnerChartEvent sign d D) := by
  let _ : CompactSpace (innerChartBall d) :=
    isCompact_iff_compactSpace.mp (innerChartBall_isCompact d)
  have hproj : IsClosed (Prod.fst '' degenerateInnerChartIncidence sign d D) :=
    isClosedMap_fst_of_compactSpace _
      (degenerateInnerChartIncidence_isClosed sign d D)
  rw [show degenerateInnerChartEvent sign d D =
      Prod.fst '' degenerateInnerChartIncidence sign d D by
    ext G
    constructor
    · rintro ⟨u, hu, hroot, hdet⟩
      exact ⟨⟨G, ⟨u, hu⟩⟩, ⟨hroot, hdet⟩, rfl⟩
    · rintro ⟨⟨Gprime, u⟩, hinc, hGprime⟩
      change Gprime = G at hGprime
      subst Gprime
      exact ⟨u.1, u.2, hinc.1, hinc.2⟩]
  exact hproj

theorem measurableSet_degenerateInnerChartEvent (sign : ℝ) (d D : ℕ) :
    MeasurableSet (degenerateInnerChartEvent sign d D) :=
  (degenerateInnerChartEvent_isClosed sign d D).measurableSet

theorem boundedDegenerateInnerChartEvent_isClosed (sign : ℝ) (d D : ℕ) (M : ℝ) :
    IsClosed (boundedDegenerateInnerChartEvent sign d D M) :=
  (degenerateInnerChartEvent_isClosed sign d D).inter
    (isClosed_le Form.continuous_bwNorm continuous_const)

theorem measurableSet_boundedDegenerateInnerChartEvent
    (sign : ℝ) (d D : ℕ) (M : ℝ) :
    MeasurableSet (boundedDegenerateInnerChartEvent sign d D M) :=
  (boundedDegenerateInnerChartEvent_isClosed sign d D M).measurableSet

/-- On each bounded coefficient ball, every degenerate critical point is detected at one point
of the explicit mesh by simultaneous smallness of the gradient and least Hessian stretch. -/
theorem exists_uniform_boundedDegenerateInnerChartEvent_grid_cover
    {d D : ℕ} (hd : 0 < d) (sign M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, 0 < m →
      boundedDegenerateInnerChartEvent sign d D M ⊆
        boundedDegenerateInnerChartGridEvent sign d D M L m := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D M
  refine ⟨L, hL, ?_⟩
  intro m hm G hG
  obtain ⟨⟨u, hu, hroot, hdet⟩, hM⟩ := hG
  obtain ⟨k, hnear⟩ := exists_innerChartGridPoint_norm_sub_le hm u hu
  let v := innerChartGridPoint m k
  have huouter : u ∈ innerChartOuterBall d := innerChartBall_subset_outerBall d hu
  have hvouter : v ∈ innerChartOuterBall d :=
    innerChartGridPoint_mem_outerBall_of_near hm u hu k hnear
  have hjet := hLip G hM u huouter v hvouter
  have hdist : ‖v - u‖ ≤ (m : ℝ)⁻¹ := by
    rw [norm_sub_rev]
    exact hnear
  have hgradPi : ‖chartGradient sign G v‖ ≤ L * (m : ℝ)⁻¹ := by
    calc
      ‖chartGradient sign G v‖ =
          ‖chartGradient sign G v - chartGradient sign G u‖ := by
        rw [hroot, sub_zero]
      _ ≤ L * ‖v - u‖ := hjet.1
      _ ≤ L * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdist hL.le
  have hgradient :
      euclideanNorm (chartGradient sign G v) ≤ (d : ℝ) * L * (m : ℝ)⁻¹ := by
    calc
      euclideanNorm (chartGradient sign G v)
          ≤ (d : ℝ) * ‖chartGradient sign G v‖ :=
        euclideanNorm_le_card_mul_norm hd _
      _ ≤ (d : ℝ) * (L * (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hgradPi (Nat.cast_nonneg d)
      _ = (d : ℝ) * L * (m : ℝ)⁻¹ := by ring
  have hstretch :
      chartMinStretch sign G v ≤ (d : ℝ) * L * (m : ℝ)⁻¹ := by
    calc
      chartMinStretch sign G v
          ≤ (d : ℝ) * ‖chartHessian sign G v - chartHessian sign G u‖ :=
        chartMinStretch_le_card_mul_norm_sub_of_det_eq_zero hd sign G u v hdet
      _ ≤ (d : ℝ) * (L * ‖v - u‖) :=
        mul_le_mul_of_nonneg_left hjet.2 (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * (L * (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdist hL.le) (Nat.cast_nonneg d)
      _ = (d : ℝ) * L * (m : ℝ)⁻¹ := by ring
  refine ⟨hM, Set.mem_iUnion.2 ⟨k, ?_⟩⟩
  exact ⟨hgradient, hstretch⟩

/-- The full degeneracy event is exhausted by its integer coefficient-radius truncations. -/
theorem degenerateInnerChartEvent_eq_iUnion_bounded (sign : ℝ) (d D : ℕ) :
    degenerateInnerChartEvent sign d D =
      ⋃ M : ℕ, boundedDegenerateInnerChartEvent sign d D M := by
  ext G
  constructor
  · intro hG
    obtain ⟨M, hM⟩ := exists_nat_ge G.bwNorm
    exact Set.mem_iUnion.2 ⟨M, hG, hM⟩
  · intro hG
    obtain ⟨M, hGM⟩ := Set.mem_iUnion.1 hG
    exact hGM.1

/-- A quantity bounded by a sequence converging to zero is itself zero. -/
theorem measure_eq_zero_of_forall_le_of_tendsto_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    (b : ℕ → ENNReal) (hb : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hbound : ∀ k, μ s ≤ b k) :
    μ s = 0 := by
  apply le_antisymm
  · exact ge_of_tendsto' hb hbound
  · exact bot_le

/-- Shrinking quantitative bounds on every coefficient-radius truncation imply nullity of the
full one-chart degeneracy event. -/
theorem measure_degenerateInnerChartEvent_eq_zero_of_bounded_shrinking_bounds
    {d D : ℕ} (sign : ℝ) (b : ℕ → ℕ → ENNReal)
    (hb : ∀ M, Filter.Tendsto (b M) Filter.atTop (𝓝 0))
    (hbound : ∀ (M k : ℕ),
      law (d + 1) D (boundedDegenerateInnerChartEvent sign d D M) ≤ b M k) :
    law (d + 1) D (degenerateInnerChartEvent sign d D) = 0 := by
  rw [degenerateInnerChartEvent_eq_iUnion_bounded]
  exact measure_iUnion_null fun M ↦
    measure_eq_zero_of_forall_le_of_tendsto_zero
      (law (d + 1) D) (boundedDegenerateInnerChartEvent sign d D M)
      (b M) (hb M) (hbound M)


theorem hasRegularInnerChartCriticalPoints_iff {d D : ℕ} (G : Form (d + 1) D) :
    HasRegularInnerChartCriticalPoints G ↔
      G ∉ degenerateInnerChartEvent 1 d D ∪ degenerateInnerChartEvent (-1) d D := by
  simp only [HasRegularInnerChartCriticalPoints, degenerateInnerChartEvent,
    Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and]

/-- Nullity of the two one-chart degeneracy events gives the almost-sure regularity input. -/
theorem ae_regularInnerChartCriticalPoints_of_null {d D : ℕ}
    (hplus : law (d + 1) D (degenerateInnerChartEvent 1 d D) = 0)
    (hminus : law (d + 1) D (degenerateInnerChartEvent (-1) d D) = 0) :
    ∀ᵐ G ∂(law (d + 1) D), HasRegularInnerChartCriticalPoints G := by
  have hplusAE : ∀ᵐ G ∂(law (d + 1) D),
      G ∉ degenerateInnerChartEvent 1 d D :=
    measure_eq_zero_iff_ae_notMem.mp hplus
  have hminusAE : ∀ᵐ G ∂(law (d + 1) D),
      G ∉ degenerateInnerChartEvent (-1) d D :=
    measure_eq_zero_iff_ae_notMem.mp hminus
  filter_upwards [hplusAE, hminusAE] with G hGplus hGminus
  rw [hasRegularInnerChartCriticalPoints_iff]
  intro hG
  rcases hG with hG | hG
  · exact hGplus hG
  · exact hGminus hG

/-- Almost-sure nondegeneracy and the geometric transfer theorem construct the complete
regular detector witness for every small-critical-Hessian event. -/
theorem ae_regularWitnesses_of_regularInnerChartCriticalPoints {d D : ℕ}
    (hregular : ∀ᵐ G ∂(law (d + 1) D), HasRegularInnerChartCriticalPoints G)
    (eps : ℝ) :
    ∀ᵐ G ∂(law (d + 1) D), SmallCriticalHessian G eps →
      Nonempty
        (RegularZeroC1Witness (chartGradient 1 G) (chartJacobian 1 G)
          (chartMinStretch 1 G) eps) ∨
      Nonempty
        (RegularZeroC1Witness (chartGradient (-1) G) (chartJacobian (-1) G)
          (chartMinStretch (-1) G) eps) := by
  filter_upwards [hregular] with G hG
  intro hsmall
  rcases exists_inner_chart_smallStretch_of_smallCriticalHessian G eps hsmall with
      hplus | hminus
  · left
    obtain ⟨u, hu, hroot, hstretch⟩ := hplus
    exact ⟨regularZeroC1Witness_chart 1 G eps u hu hroot
      (hG.1 u hu hroot) hstretch⟩
  · right
    obtain ⟨u, hu, hroot, hstretch⟩ := hminus
    exact ⟨regularZeroC1Witness_chart (-1) G eps u hu hroot
      (hG.2 u hu hroot) hstretch⟩

/-- Concrete detector input after all chart functions and their measurability have been
proved.  The remaining fields are the almost-sure nondegeneracy theorem and the
frozen-Gaussian expectation bounds. -/
structure HasConcreteTwoChartDetectorEstimate (d D q : ℕ) where
  dimension_pos : 0 < d
  C : ℝ
  eps0 : ℝ
  C_pos : 0 < C
  eps0_pos : 0 < eps0
  regularCriticalPoints :
    ∀ᵐ G ∂(law (d + 1) D), HasRegularInnerChartCriticalPoints G
  expected_weighted_plus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector (chartGradient 1) (chartJacobian 1)
        (chartMinStretch 1) eps j G ∂(law (d + 1) D) ≤
          ENNReal.ofReal (C * eps ^ 2)
  expected_weighted_minus_le : ∀ eps, 0 < eps → eps ≤ eps0 → ∀ j,
    ∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
      chartRegularZeroDetector (chartGradient (-1)) (chartJacobian (-1))
        (chartMinStretch (-1)) eps j G ∂(law (d + 1) D) ≤
          ENNReal.ofReal (C * eps ^ 2)

/-- The concrete chart detector discharges all six measurability fields of the analytic-data
interface. -/
def HasConcreteTwoChartDetectorEstimate.toAnalyticData
    {d D q : ℕ} (h : HasConcreteTwoChartDetectorEstimate d D q) :
    HasLocalTwoChartC1DetectorAnalyticData d (d + 1) D q where
  dimension_pos := h.dimension_pos
  C := h.C
  eps0 := h.eps0
  C_pos := h.C_pos
  eps0_pos := h.eps0_pos
  ZPlus := chartGradient 1
  ZMinus := chartGradient (-1)
  jacobianPlus := chartJacobian 1
  jacobianMinus := chartJacobian (-1)
  minStretchPlus := chartMinStretch 1
  minStretchMinus := chartMinStretch (-1)
  measurable_ZPlus := measurable_chartGradient 1
  measurable_ZMinus := measurable_chartGradient (-1)
  measurable_jacobianPlus := measurable_chartJacobian 1
  measurable_jacobianMinus := measurable_chartJacobian (-1)
  measurable_minStretchPlus := measurable_chartMinStretch 1
  measurable_minStretchMinus := measurable_chartMinStretch (-1)
  regularWitnesses := fun eps _heps _heps0 ↦
    ae_regularWitnesses_of_regularInnerChartCriticalPoints h.regularCriticalPoints eps
  expected_weighted_plus_le := h.expected_weighted_plus_le
  expected_weighted_minus_le := h.expected_weighted_minus_le

/-- Concrete chart estimates at the two coefficient-radius weights used by normalization. -/
def HasRequiredConcreteTwoChartDetectorEstimates (d D : ℕ) : Prop :=
  Nonempty (HasConcreteTwoChartDetectorEstimate d D 0) ∧
    Nonempty (HasConcreteTwoChartDetectorEstimate d D 4)

theorem hasRequiredLocalTwoChartC1DetectorAnalyticData_of_concrete
    {d D : ℕ} (h : HasRequiredConcreteTwoChartDetectorEstimates d D) :
    HasRequiredLocalTwoChartC1DetectorAnalyticData d (d + 1) D := by
  obtain ⟨hzero⟩ := h.1
  obtain ⟨hfour⟩ := h.2
  exact ⟨⟨hzero.toAnalyticData⟩, ⟨hfour.toAnalyticData⟩⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
