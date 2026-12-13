import OptimalConvergenceRates.AverageCase.UpperBounds.HermitianCoercivity
import OptimalConvergenceRates.AverageCase.UpperBounds.MinimizerHessian
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianMatrix

/-!
# Coercive chart Hessians at sphere minimizers

The good-event stretch bound and second-order minimality combine, through the Hermitian
spectral theorem, to give a quadratic lower bound for inner stereographic chart Hessians.
-/

open MvPolynomial Set Finset Matrix
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem stereographicDifferential_injective {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    Function.Injective (stereographicDifferential sign u) := by
  intro v w hvw
  have hzero : stereographicDifferential sign u (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hnorm := euclideanNorm_stereographicDifferential hsign u (v - w)
  rw [hzero] at hnorm
  have hnormzero : euclideanNorm (v - w) = 0 := by
    have hprod : chartScale u * euclideanNorm (v - w) = 0 := by
      simpa [euclideanNorm] using hnorm.symm
    exact (mul_eq_zero.mp hprod).resolve_left (chartScale_pos u).ne'
  have hlpzero : WithLp.toLp 2 (v - w) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_toLp_eq_euclideanNorm]
    exact hnormzero
  have hsubzero : v - w = 0 := by
    apply WithLp.toLp_injective 2
    simpa using hlpzero
  exact sub_eq_zero.mp hsubzero

theorem chartHessian_quadratic_eq_tangentHessian_of_minimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u w : Fin d → ℝ)
    (hx : stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial) :
    dot (chartHessian sign G u w) w =
      dot (G.tangentHessianApply (stereographic sign u)
        (stereographicDifferential sign u w))
        (stereographicDifferential sign u w) := by
  have hcritical := sphereGradient_eq_zero_of_mem_sphereMinimizerSet G hx
  let T := G.tangentHessianApply (stereographic sign u)
    (stereographicDifferential sign u w)
  have hexpand : stereographicDifferential sign u w =
      ∑ b, w b • stereographicDifferential sign u (Pi.single b 1) := by
    calc
      stereographicDifferential sign u w =
          stereographicDifferential sign u
            (∑ b, w b • Pi.single b 1) :=
        congrArg (stereographicDifferential sign u) (pi_eq_sum_univ' w)
      _ = ∑ b, stereographicDifferential sign u (w b • Pi.single b 1) := by
        rw [map_sum]
      _ = ∑ b, w b • stereographicDifferential sign u (Pi.single b 1) := by
        apply Finset.sum_congr rfl
        intro b _hb
        rw [map_smul]
  have hcomponent (b : Fin d) :
      chartHessian sign G u w b =
        dot (G.tangentHessianApply (stereographic sign u)
          (stereographicDifferential sign u w))
          (stereographicDifferential sign u (Pi.single b 1)) :=
    chartHessian_apply_apply_of_sphereGradient_eq_zero hsign G u w b hcritical
  unfold dot
  simp_rw [hcomponent]
  simp_rw [dot]
  rw [hexpand]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro b _hb
  ring

theorem chartHessian_quadratic_nonneg_of_minimizer {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u w : Fin d → ℝ)
    (hx : stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial) :
    0 ≤ dot (chartHessian sign G u w) w := by
  rw [chartHessian_quadratic_eq_tangentHessian_of_minimizer hsign G u w hx]
  apply minimizer_tangentHessian_quadratic_nonneg_of_tangent G hx
  exact dot_stereographic_stereographicDifferential_eq_zero hsign u w

theorem chartScale_one_le_of_euclideanNorm_le_one {d : ℕ}
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1) :
    1 ≤ chartScale u := by
  have hsum0 : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsqrt : Real.sqrt (∑ i, u i ^ 2) ≤ 1 := by
    simpa [euclideanNorm] using hu
  have hsum : ∑ i, u i ^ 2 ≤ 1 := by
    nlinarith [Real.sq_sqrt hsum0, Real.sqrt_nonneg (∑ i, u i ^ 2)]
  rw [chartScale]
  apply (le_div_iff₀ (chartDenominator_pos u)).2
  unfold chartDenominator
  linarith

theorem GoodAtScale.chartHessian_unit_stretch {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) {G : Form (d + 1) D} {t : ℝ}
    (hgood : GoodAtScale G t) (_ht : 0 < t)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial)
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
  have hcritical := sphereGradient_eq_zero_of_mem_sphereMinimizerSet G hx
  have hchart := euclideanNorm_chartHessian_unitDirection hsign G u z hztangent hcritical
  rw [hunitdir] at hchart
  have hT := hgood.minimizer_tangentHessian_strictStretch hx hznorm hztangent
  rw [hchart]
  have haone : 1 ≤ a := chartScale_one_le_of_euclideanNorm_le_one hu
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  exact hT.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) ha2)

theorem GoodAtScale.chartHessian_quadratic_lower {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) {G : Form (d + 1) D} {t : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereMinimizerSet G.toMvPolynomial)
    (w : Fin d → ℝ) :
    t * euclideanNorm w ^ 2 ≤ dot (chartHessian sign G u w) w := by
  rw [← chartHessianMatrix_mulVec, dot_comm]
  apply hermitian_quadratic_lower_of_nonneg_of_unit_stretch
    (t := t) (v := w) (chartHessianMatrix_isHermitian sign G u)
  · intro v
    rw [chartHessianMatrix_mulVec]
    simpa [dot_comm] using
      (chartHessian_quadratic_nonneg_of_minimizer hsign G u v hx)
  · intro v hv
    rw [chartHessianMatrix_mulVec]
    exact hgood.chartHessian_unit_stretch hsign ht hu hx v hv

end OptimalConvergenceRates.AverageCase.UpperBounds
