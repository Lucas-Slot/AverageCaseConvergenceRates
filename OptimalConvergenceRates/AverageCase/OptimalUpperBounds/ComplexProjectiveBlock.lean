import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureBlockVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealTiltInverse

/-! The exact multiplier formula for homogeneous Taylor directions on
the complex parameter disk of the physical stationary section. -/

noncomputable section
open Finset MvPolynomial Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def evalComplex {n : ℕ} (z : Fin n → ℂ) : MvPolynomial (Fin n) ℝ →+* ℂ := eval₂Hom ofRealHom z

theorem evalComplex_affinePullback {n : ℕ} (p : Fin n → ℝ) (U : ChartFrame n) (z : Fin n → ℂ)
    (Q : MvPolynomial (Fin n) ℝ) :
    evalComplex z (affinePullback p U Q) = evalComplex (realSlice p + complexFrame U z) Q := by
  have H : (evalComplex z).comp (affinePullback p U).toRingHom = evalComplex (realSlice p + complexFrame U z) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [affinePullback,evalComplex]
    · intro i
      simp [affinePullback,affineCoordinates,evalComplex,complexFrame_apply,realSlice]
  exact RingHom.congr_fun H Q

theorem evalComplex_chartNumerator {n D : ℕ} (F : Form (n+1) D) (z : Fin n → ℂ) :
    evalComplex z (exponentPolynomial tangentExponent F) = chartNumerator F z := by
  change evalComplex z (∑ i, monomial (tangentExponent i) (F i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [evalComplex,eval₂Hom_monomial,Finsupp.prod_fintype]
  · simp
  · simp

theorem evalComplex_rationalDenominator {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (U : ChartFrame n) (z : Fin n → ℂ) :
    evalComplex z (rationalDenominator d p U) = (chartDenominator (realSlice p + complexFrame U z))^d := by
  rw [rationalDenominator,evalComplex_affinePullback]
  simp [evalComplex,chartDenominator]

theorem complex_projective_block_value {n d j : ℕ} (hj : j ≤ 2*d) (p : Fin n → ℝ) (U : ChartFrame n)
    (S : JetSpace n (2*d)) (hS : S.val.IsHomogeneous j) (z : Fin n → ℂ) :
    let D := rationalDenominator d p U
    let D' := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries (Fin n) ℝ)
    projectiveValue ((fullProjectiveJet (d := d) p U).symm S) (realSlice p+complexFrame U z) =
      evalComplex z S.val * (evalComplex z D'/evalComplex z D) := by
  intro D D'
  let F := (fullProjectiveJet (d := d) p U).symm S
  have hnum := congrArg (evalComplex z) (fullProjectiveJet_numerator (d := d) p U S)
  rw [evalComplex_affinePullback,evalComplex_chartNumerator] at hnum
  have hmul := truncTotal_homogeneous_product hj D S.val hS
  rw [MvPolynomial.coe_mul] at hmul
  change (jetMul (D : MvPowerSeries _ ℝ) S).val = D'*S.val at hmul
  change chartNumerator F _ = evalComplex z (jetMul (D : MvPowerSeries _ ℝ) S).val at hnum
  change chartNumerator F _ / _ = _
  rw [hnum,hmul,map_mul,←evalComplex_rationalDenominator]
  change evalComplex z D' * evalComplex z S.val / evalComplex z D = _
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
