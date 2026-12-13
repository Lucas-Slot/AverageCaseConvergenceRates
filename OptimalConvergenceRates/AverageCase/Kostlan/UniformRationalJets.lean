import OptimalConvergenceRates.AverageCase.Kostlan.RationalJetLaw
import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientCalculus
import Mathlib.Topology.Algebra.Group.Matrix

/-! Uniform projective jet densities for bounded centers and bounded frame changes. -/

noncomputable section

open Finset MvPolynomial MeasureTheory Set Metric
open scoped ENNReal Classical
namespace OptimalConvergenceRates.AverageCase.Kostlan

/-- Translation and linear coefficients of the forward and inverse affine substitutions.
Allowing all coefficients to vary freely gives a Euclidean parameter space. -/
abbrev FrameParameters (n : ℕ) :=
  ((Fin n → ℝ) × (Fin n → Fin n → ℝ)) × ((Fin n → ℝ) × (Fin n → Fin n → ℝ))

def frameParameters {n : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) : FrameParameters n :=
  ((x, fun i j ↦ U (Pi.single j 1) i),
   (-(U.symm x), fun i j ↦ U.symm (Pi.single j 1) i))

def matrixAffineCoordinates {n : ℕ} (v : (Fin n → ℝ) × (Fin n → Fin n → ℝ)) (i : Fin n) :
    MvPolynomial (Fin n) ℝ := C (v.1 i) + ∑ j, C (v.2 i j) * X j

private theorem subst_smooth {n : ℕ} (inv : Bool) (i : Fin n) :
    CoeffSmooth (fun v : FrameParameters n ↦ matrixAffineCoordinates (if inv then v.2 else v.1) i) := by
  cases inv <;> simp only [Bool.false_eq_true, if_false, if_true] <;> apply CoeffSmooth.add (CoeffSmooth.scalar (by fun_prop)) <;>
    apply CoeffSmooth.sum <;> intro j _ <;>
    exact (CoeffSmooth.scalar (by fun_prop)).mul (CoeffSmooth.const (X j))

private def weightedInput {n d q : ℕ} (z : PoleJetIndex n (2 * d) q → ℝ)
    (v : FrameParameters n) : MvPolynomial (Fin n) ℝ :=
  aeval (matrixAffineCoordinates v.1) ((1 + ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ d) * jetPolynomial z

private theorem weightedInput_smooth {n d q : ℕ} (z : PoleJetIndex n (2 * d) q → ℝ) :
    CoeffSmooth (weightedInput z) :=
  (CoeffSmooth.substitute _ _ (subst_smooth false)).mul (CoeffSmooth.const _)

private def inversePolynomial {n d q : ℕ} (z : PoleJetIndex n (2 * d) q → ℝ)
    (v : FrameParameters n) : MvPolynomial (Fin n) ℝ :=
  ∑ a : PoleJetIndex n (2 * d) q,
    C ((weightedInput z v).coeff (tangentExponent a.val)) *
      aeval (matrixAffineCoordinates v.2) (MvPolynomial.monomial (tangentExponent a.val) (1 : ℝ))

private theorem inversePolynomial_smooth {n d q : ℕ} (z : PoleJetIndex n (2 * d) q → ℝ) :
    CoeffSmooth (inversePolynomial z) := by
  unfold inversePolynomial
  apply CoeffSmooth.sum
  intro a _
  exact (CoeffSmooth.scalar (weightedInput_smooth z _)).mul
    (CoeffSmooth.substitute _ _ (subst_smooth true))

private theorem inversePolynomial_eq {n d q : ℕ} (hq : q ≤ 2 * d)
    (x : Fin n → ℝ) (U : ChartFrame n) (z : PoleJetIndex n (2 * d) q → ℝ) :
    let v := frameParameters x U
    let j := jetMul (q := q) ((rationalDenominator d x U) : MvPowerSeries (Fin n) ℝ)
      (jetCoordinatesEquiv hq z)
    inversePolynomial z v = affinePullback (-(U.symm x)) U.symm j.val := by
  classical
  intro v j
  have hc (a : PoleJetIndex n (2 * d) q) :
      j.val.coeff (tangentExponent a.val) = (weightedInput z v).coeff (tangentExponent a.val) := by
    change (((rationalDenominator d x U : MvPowerSeries (Fin n) ℝ) *
      (jetPolynomial z : MvPowerSeries (Fin n) ℝ)).truncTotal (q+1)).coeff _ = _
    rw [MvPowerSeries.coeff_truncTotal, ← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]
    · rfl
    · rw [Finsupp.degree_eq_sum]
      exact Nat.lt_succ_of_le a.property
  have hj := congrArg Subtype.val ((jetCoordinatesEquiv hq).apply_symm_apply j)
  change jetPolynomial (fun a ↦ j.val.coeff (tangentExponent a.val)) = j.val at hj
  rw [← hj, jetPolynomial, map_sum, inversePolynomial]
  apply sum_congr rfl
  intro a _
  rw [hc]
  let b := (weightedInput z v).coeff (tangentExponent a.val)
  let e := tangentExponent a.val
  change C b * aeval (matrixAffineCoordinates v.2) (MvPolynomial.monomial e 1) =
    aeval (matrixAffineCoordinates v.2) (MvPolynomial.monomial e b)
  simpa only [C_mul_monomial, mul_one, aeval_C, algebraMap_eq] using
    (map_mul (aeval (R := ℝ) (matrixAffineCoordinates v.2)) (C b) (MvPolynomial.monomial e 1)).symm

private def inverseMatrix {n d q : ℕ} (v : FrameParameters n) :
    Matrix (PoleJetIndex n (2 * d) q) (PoleJetIndex n (2 * d) q) ℝ :=
  fun i j ↦ (inversePolynomial (Pi.single j 1) v).coeff (tangentExponent i.val)

private theorem inverseMatrix_eq {n d q : ℕ} (hq : q ≤ 2 * d) (x : Fin n → ℝ) (U : ChartFrame n) :
    inverseMatrix (frameParameters x U) =
      LinearMap.toMatrix' (projectiveJetEquiv hq x U).symm.toLinearMap := by
  ext i j
  change (inversePolynomial (Pi.single j 1) _).coeff _ = _
  rw [inversePolynomial_eq hq]
  rfl

/-- The determinant loss in the projective jet law is bounded uniformly throughout
each bounded set of forward and inverse affine chart parameters. -/
theorem projectiveJet_det_bound {n d q : ℕ} (hq : q ≤ 2 * d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ) (U : ChartFrame n),
      ‖frameParameters x U‖ ≤ B → |LinearMap.det (projectiveJetEquiv hq x U).symm.toLinearMap| ≤ C := by
  classical
  have hm : Continuous (@inverseMatrix n d q) := continuous_pi fun i ↦ continuous_pi fun j ↦
    (inversePolynomial_smooth (Pi.single j 1) (tangentExponent i.val)).continuous
  have hdet : Continuous (fun v ↦ (@inverseMatrix n d q v).det) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : FrameParameters n) B).bddAbove_image
    hdet.abs.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro x U hx
  rw [← LinearMap.det_toMatrix', ← inverseMatrix_eq]
  exact (hC (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))).trans (le_max_left ..)

/-- A single Gaussian density bound for all fixed frames and centers in a bounded atlas. -/
theorem uniform_projectiveTaylorBlock_volume {n d q : ℕ} (hq : q ≤ 2 * d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters x U‖ ≤ B →
      ∀ S : Set (PoleJetIndex n (2 * d) q → ℝ), MeasurableSet S →
        law (n+1) (2 * d) (projectiveTaylorBlock hq x U ⁻¹' S) ≤ ENNReal.ofReal C * volume S := by
  obtain ⟨A, hA, ha⟩ := projectiveTaylorBlock_volume hq
  obtain ⟨K, hK, hk⟩ := projectiveJet_det_bound hq B
  refine ⟨A*K, mul_pos hA hK, ?_⟩
  intro x U hx S hS
  apply (ha x U S hS).trans
  rw [ENNReal.ofReal_mul hA.le, mul_assoc]
  gcongr
  exact hk x U hx

end OptimalConvergenceRates.AverageCase.Kostlan
