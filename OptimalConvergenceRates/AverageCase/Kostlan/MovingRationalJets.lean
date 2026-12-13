import OptimalConvergenceRates.AverageCase.Kostlan.UniformRationalJets

/-! Joint continuity of the full rational Taylor block in Gaussian coefficients,
translation and matrix coordinates, including singular matrices. -/

noncomputable section

open Finset MvPolynomial Set Metric
open scoped Classical
namespace OptimalConvergenceRates.AverageCase.Kostlan

abbrev AffineParameters (n : ℕ) := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

abbrev MovingParameters (n d : ℕ) := Form (n+1) (2 * d) × AffineParameters n

private def movingNumerator {n d : ℕ} (u : MovingParameters n d) : MvPolynomial (Fin n) ℝ :=
  aeval (R := ℝ) (matrixAffineCoordinates u.2) (exponentPolynomial tangentExponent u.1)

private def movingDenominator {n d : ℕ} (u : MovingParameters n d) : MvPolynomial (Fin n) ℝ :=
  aeval (R := ℝ) (matrixAffineCoordinates u.2)
    ((1 + ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ d)

private theorem coord_smooth {n d : ℕ} (i : Fin n) :
    CoeffSmooth (fun u : MovingParameters n d ↦ matrixAffineCoordinates u.2 i) := by
  apply CoeffSmooth.add (CoeffSmooth.scalar (by fun_prop))
  apply CoeffSmooth.sum
  intro j _
  exact (CoeffSmooth.scalar (by fun_prop)).mul (CoeffSmooth.const (X j))

set_option maxHeartbeats 800000 in
private theorem num_smooth (n d : ℕ) : CoeffSmooth (@movingNumerator n d) := by
  let e (a : MonomialIndex (n+1) (2 * d)) := tangentExponent a
  have he (u : MovingParameters n d) : movingNumerator u =
      ∑ a, C (u.1 a) * aeval (R := ℝ) (matrixAffineCoordinates u.2) (MvPolynomial.monomial (e a) 1) := by
    change aeval _ (∑ a, MvPolynomial.monomial (e a) (u.1 a)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    simpa only [C_mul_monomial, mul_one, aeval_C, algebraMap_eq] using
      map_mul (aeval (R := ℝ) (matrixAffineCoordinates u.2)) (C (u.1 a)) (MvPolynomial.monomial (e a) 1)
  simp_rw [funext he]
  apply CoeffSmooth.sum
  intro a _
  exact (CoeffSmooth.scalar (by fun_prop)).mul (CoeffSmooth.substitute _ _ coord_smooth)

private theorem den_smooth (n d : ℕ) : CoeffSmooth (@movingDenominator n d) :=
  CoeffSmooth.substitute _ _ coord_smooth

private theorem den_unit {n d : ℕ} (u : MovingParameters n d) :
    MvPowerSeries.constantCoeff (movingDenominator u : MvPowerSeries (Fin n) ℝ) ≠ 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  change eval 0 (eval₂ C (matrixAffineCoordinates u.2) _) ≠ 0
  rw [← eval_assoc]
  simp only [map_pow, map_add, map_one, map_sum, eval_X, matrixAffineCoordinates, eval_C,
    map_mul, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  positivity

private theorem inverse_coeff_continuous {E : Type*} [TopologicalSpace E] {n : ℕ}
    (A : E → MvPowerSeries (Fin n) ℝ)
    (hA : ∀ e, Continuous fun x ↦ MvPowerSeries.coeff e (A x))
    (h₀ : ∀ x, (A x).constantCoeff ≠ 0) (e : Fin n →₀ ℕ) :
    Continuous fun x ↦ MvPowerSeries.coeff e (A x)⁻¹ := by
  classical
  have hc : Continuous fun x ↦ (A x).constantCoeff :=
    by simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hA 0
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    rw [show (fun x ↦ MvPowerSeries.coeff e (A x)⁻¹) = _ from
      funext (fun x ↦ MvPowerSeries.coeff_inv e (A x))]
    by_cases he : e = 0
    · simp only [he, if_true]
      exact hc.inv₀ h₀
    · simp only [he, if_false]
      apply (hc.inv₀ h₀).neg.mul
      apply continuous_finsetSum
      intro v _
      split_ifs with hv
      · exact (hA _).mul (ih _ hv)
      · exact continuous_const

/-- All input variables are ordinary Euclidean parameters. In particular this expression
can be tested on a measurable product space of centers and candidate frames. -/
def movingTaylorBlock {n d q : ℕ} (u : MovingParameters n d) (i : PoleJetIndex n (2 * d) q) : ℝ :=
  let a := (movingDenominator u : MvPowerSeries (Fin n) ℝ)
  let N := finiteJet n q (movingNumerator u : MvPowerSeries (Fin n) ℝ)
  (jetMul a⁻¹ N).val.coeff (tangentExponent i.val)

theorem movingTaylorBlock_eq {n d q : ℕ} (hq : q ≤ 2 * d) (G : Form (n+1) (2 * d))
    (x : Fin n → ℝ) (U : ChartFrame n) :
    movingTaylorBlock (q := q) (G, (frameParameters x U).1) = projectiveTaylorBlock hq x U G := rfl

theorem continuous_movingTaylorBlock (n d q : ℕ) : Continuous (@movingTaylorBlock n d q) := by
  apply continuous_pi
  intro i
  let A (u : MovingParameters n d) := (movingDenominator u : MvPowerSeries (Fin n) ℝ)
  let N (u : MovingParameters n d) := (movingNumerator u : MvPowerSeries (Fin n) ℝ)
  have hc (e) : Continuous fun u ↦ MvPowerSeries.coeff e (A u)⁻¹ := by
    apply inverse_coeff_continuous A _ den_unit
    intro e
    simpa only [A, MvPolynomial.coeff_coe] using (den_smooth n d e).continuous
  change Continuous fun u ↦ ((A u)⁻¹ *
    (((N u).truncTotal (q+1) : MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ)).truncTotal (q+1) |>.coeff _
  simp only [MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs
  · simp only [MvPowerSeries.coeff_mul, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
    apply continuous_finsetSum
    intro v _
    apply (hc _).mul
    split_ifs
    · simpa only [N, MvPolynomial.coeff_coe] using (num_smooth n d _).continuous
    · exact continuous_const
  · exact continuous_const

/-- Unrestricted jet slots on any compact coefficient and frame box have one common
finite bound, independent of the sample and of the choice of center. -/
theorem movingTaylorBlock_bounded (n d q : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MovingParameters n d, ‖u‖ ≤ B → ‖movingTaylorBlock (q := q) u‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : MovingParameters n d) B).bddAbove_image
    (continuous_movingTaylorBlock n d q).norm.continuousOn
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun u hu ↦
    (hC (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hu))).trans (le_max_left ..)⟩

end OptimalConvergenceRates.AverageCase.Kostlan
