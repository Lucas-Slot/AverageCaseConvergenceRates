import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexMultiplierBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureSoftVariation

/-! The physical variation in a pure binary jet on the complex stationary chart.
The error is measured relative to the value of the homogeneous polynomial,
so it also vanishes on the complex zero set of that polynomial. -/

noncomputable section
open Finset MvPolynomial Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem complexFrame_trans_apply {n : ℕ} (T U : ChartFrame n) (w : Fin n → ℂ) :
    complexFrame (T.trans U) w = complexFrame U (complexFrame T w) := by
  have hw : w = ∑ i, w i • realSlice (Pi.single i (1 : ℝ)) := by
    ext1 j
    simp [Finset.sum_apply, realSlice, Pi.single_apply, apply_ite, mul_ite]
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, complexFrame_real, LinearEquiv.trans_apply]

theorem evalComplex_scaled {n j : ℕ} {A : MvPolynomial (Fin n) ℝ}
    (hA : A.IsHomogeneous j) (v : Fin n → ℂ) (t : ℂ) :
    evalComplex (fun i ↦ t*v i) A = t^j * evalComplex v A := by
  change MvPolynomial.eval₂ ofRealHom _ A = _ * MvPolynomial.eval₂ ofRealHom _ A
  rw [eval₂_eq',eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e.degree = j := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hA.coeff_eq_zero hn)
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hdeg]
  ring

theorem complex_block_soft {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (w : Fin (3+h) → ℂ) (i : Fin 2) :
    complexFrame (coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)) w (softFlagEmbedding h i) =
      ((δ*a : ℝ) : ℂ)*w (softFlagEmbedding h i) := by
  rw [complexFrame_apply]
  simp_rw [coordinateBlockFrame_soft]
  simp [Pi.single_apply, apply_ite, mul_ite, ite_mul]

theorem complex_pure_soft_variation {h d j : ℕ} (hj : j ≤ 2*d)
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
    (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j)
    (x : Fin 2 → ℂ) (v : Fin (1+h) → ℂ) (w : Fin (3+h) → ℂ) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)
    let y := complexFrame E w
    let D := rationalDenominator d p U
    let T := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries _ ℝ)
    let κ := complexTiltMultiplier d p (complexFrame U y)
    let F := (fullProjectiveJet p U).symm (pureSoftJet hj A hA)
    w + tiltError d (univ.map (softFlagEmbedding h)) p (complexFrame (E.trans U)) w =
      packFlagProduct h (x,v) → κ ≠ 0 →
    projectiveValue F (realSlice p + complexFrame (E.trans U) w) =
      (((δ*a : ℝ) : ℂ)^j*evalComplex x A) * ((evalComplex y T / evalComplex y D)/κ^j) := by
  intro E y D T κ F he hκ
  let u (i : Fin 2) := w (softFlagEmbedding h i)
  have hx (i : Fin 2) : x i = κ*u i := by
    have H := congrFun he (softFlagEmbedding h i)
    rw [show packFlagProduct h (x,v) (softFlagEmbedding h i) = x i from (packFlagProduct_axes (x,v)).1 i,
      Pi.add_apply,tiltError,
      if_pos (Finset.mem_map_of_mem _ (mem_univ i)),complexFrame_trans_apply] at H
    rw [←H]
    dsimp only [κ,complexTiltMultiplier,y,u]
    ring
  have hev : evalComplex y (pureSoftJet hj A hA).val =
      ((δ*a : ℝ) : ℂ)^j * evalComplex u A := by
    change eval₂Hom ofRealHom y (rename (softFlagEmbedding h) A) = _
    rw [eval₂Hom_rename]
    change evalComplex (fun i ↦ y (softFlagEmbedding h i)) A = _
    simpa only [y,E,complex_block_soft,u] using evalComplex_scaled hA u ((δ*a:ℝ):ℂ)
  have hval := complex_projective_block_value hj p U (pureSoftJet hj A hA)
    hA.rename_isHomogeneous y
  rw [complexFrame_trans_apply]
  change projectiveValue F (realSlice p + complexFrame U y) = _
  rw [hval,hev,show x = fun i ↦ κ*u i from funext hx,evalComplex_scaled hA]
  dsimp only [D,T]
  field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
