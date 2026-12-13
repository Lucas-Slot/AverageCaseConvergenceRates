import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinima
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianStability
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartMinimizerCoercivity

/-!
# Coercive chart Hessians at all spherical local minima

The good-event singular-stretch bound combines with chart second-order Fermat to give the
positive quadratic lower bound needed for patches around every local minimum.
-/

open MvPolynomial Set Finset Matrix
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem GoodAtScale.chartHessian_unit_stretch_of_localMinimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) {G : Form (d + 1) D} {t : ℝ}
    (hgood : GoodAtScale G t) (_ht : 0 < t)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (w : Fin d → ℝ) (hw : euclideanNorm w = 1) :
    t < euclideanNorm (chartHessian sign G u w) := by
  let a := chartScale u
  let p := stereographicDifferential sign u w
  let z : Fin (d + 1) → ℝ := fun i ↦ a⁻¹ * p i
  have ha : 0 < a := chartScale_pos u
  have hpnorm : euclideanNorm p = a := by
    rw [show p = stereographicDifferential sign u w by rfl,
      euclideanNorm_stereographicDifferential hsign, hw, mul_one]
  have hznorm : euclideanNorm z = 1 := by
    rw [show z = fun i ↦ a⁻¹ * p i by rfl, euclideanNorm_const_mul,
      abs_of_pos (inv_pos.mpr ha), hpnorm, inv_mul_cancel₀ ha.ne']
  have hztangent : dot (stereographic sign u) z = 0 := by
    rw [show z = fun i ↦ a⁻¹ * p i by rfl, dot_const_mul]
    rw [show p = stereographicDifferential sign u w by rfl,
      dot_stereographic_stereographicDifferential_eq_zero hsign, mul_zero]
  have hunitdir : stereographicUnitDirection sign u z = w := by
    apply stereographicDifferential_injective hsign u
    rw [stereographicDifferential_unitDirection hsign u z hztangent]
    change (fun i ↦ a * (a⁻¹ * p i)) = p
    funext i
    field_simp
  have hcritical := sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet G hx
  have hchart := euclideanNorm_chartHessian_unitDirection hsign G u z hztangent hcritical
  rw [hunitdir] at hchart
  have hxnorm : euclideanNorm (stereographic sign u) = 1 :=
    euclideanNorm_stereographic hsign u
  have hT := hgood.hasCriticalHessianStrictStretch
    (stereographic sign u) z hxnorm hznorm hztangent hcritical
  rw [hchart]
  have haone : 1 ≤ a := chartScale_one_le_of_euclideanNorm_le_one hu
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  exact hT.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) ha2)

theorem GoodAtScale.chartHessian_quadratic_lower_of_localMinimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) {G : Form (d + 1) D} {t : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (w : Fin d → ℝ) :
    t * euclideanNorm w ^ 2 ≤ dot (chartHessian sign G u w) w := by
  rw [← chartHessianMatrix_mulVec, dot_comm]
  apply hermitian_quadratic_lower_of_nonneg_of_unit_stretch
    (t := t) (v := w) (chartHessianMatrix_isHermitian sign G u)
  · intro v
    rw [chartHessianMatrix_mulVec]
    simpa [dot_comm] using
      (chartHessian_quadratic_nonneg_of_localMinimizer hsign G u v hx)
  · intro v hv
    rw [chartHessianMatrix_mulVec]
    exact hgood.chartHessian_unit_stretch_of_localMinimizer hsign ht hu hx v hv

theorem GoodAtScale.chartHessian_quadratic_lower_near_localMinimizer {d D : ℕ}
    (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t L : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t) (_hL : 0 ≤ L)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (v : Fin d → ℝ)
    (hvariation : ‖chartHessian sign G v - chartHessian sign G u‖ ≤
      L * ‖v - u‖)
    (hclose : 2 * (d : ℝ) * L * ‖v - u‖ ≤ t)
    (w : Fin d → ℝ) :
    (t / 2) * euclideanNorm w ^ 2 ≤ dot (chartHessian sign G v w) w := by
  let A := chartHessian sign G v - chartHessian sign G u
  have hcenter := hgood.chartHessian_quadratic_lower_of_localMinimizer hsign ht hu hx w
  have herror : |dot (A w) w| ≤
      (t / 2) * euclideanNorm w ^ 2 := by
    calc
      |dot (A w) w| ≤ (d : ℝ) * ‖A‖ * euclideanNorm w ^ 2 :=
        abs_dot_continuousLinearMap_le_card_mul_opNorm hd A w
      _ ≤ ((d : ℝ) * (L * ‖v - u‖)) * euclideanNorm w ^ 2 := by
        gcongr
      _ ≤ (t / 2) * euclideanNorm w ^ 2 := by
        gcongr
        nlinarith
  have hdiff : dot (A w) w =
      dot (chartHessian sign G v w) w - dot (chartHessian sign G u w) w := by
    dsimp [A]
    change dot (fun i ↦ chartHessian sign G v w i - chartHessian sign G u w i) w = _
    unfold dot
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hdiff] at herror
  have hlowerError := (abs_le.mp herror).1
  nlinarith


end OptimalConvergenceRates.AverageCase.UpperBounds
