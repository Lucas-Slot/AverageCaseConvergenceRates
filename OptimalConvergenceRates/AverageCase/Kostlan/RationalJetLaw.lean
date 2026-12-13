import OptimalConvergenceRates.AverageCase.Kostlan.AffineJetChange
import OptimalConvergenceRates.AverageCase.Kostlan.ConditionalJetLaw

/-! Gaussian density of the projective quotient jets in translated and rotated affine coordinates. -/

noncomputable section

open Finset MvPolynomial MeasureTheory Set
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.Kostlan

def exponentPolynomial {n : ℕ} {I : Type*} [Fintype I] (e : I → Fin n →₀ ℕ) :
    (I → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun z := ∑ i, MvPolynomial.monomial (e i) (z i)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' t x := by simp [smul_sum, Pi.smul_apply, smul_monomial]

def rationalDenominator {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (U : ChartFrame n) :
    MvPolynomial (Fin n) ℝ :=
  affinePullback x U ((1+∑ i, (X i)^2)^d)

theorem rationalDenominator_unit {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (U : ChartFrame n) :
    MvPowerSeries.constantCoeff ((rationalDenominator d x U):MvPowerSeries (Fin n) ℝ) ≠ 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, rationalDenominator, eval_affinePullback]
  simp only [map_zero,add_zero,map_pow,map_add,map_one,map_sum,eval_X]
  positivity

private def polynomialJet (n q : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] JetSpace n q :=
  let inc : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPowerSeries (Fin n) ℝ :=
    { toFun := fun p : MvPolynomial (Fin n) ℝ ↦ (p : MvPowerSeries (Fin n) ℝ)
      map_add' := fun p u ↦ MvPolynomial.coe_add p u
      map_smul' := fun t p ↦ by exact MvPolynomial.coe_smul p t }
  (finiteJet n q).comp inc

def rationalJetMap {n D q : ℕ} (hq : q ≤ D) (d : ℕ) (x : Fin n → ℝ) (U : ChartFrame n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (PoleJetIndex n D q → ℝ) :=
  (jetCoordinatesEquiv hq).symm.toLinearMap ∘ₗ
    (quotientJetEquiv _ (rationalDenominator_unit d x U)).toLinearMap ∘ₗ
    polynomialJet n q ∘ₗ (affinePullback x U).toLinearMap

/-- All orders through `q` of the translated rational chart, in monomial Taylor coordinates. -/
def projectiveTaylorBlock {n d q : ℕ} (hq : q ≤ 2 * d) (x : Fin n → ℝ) (U : ChartFrame n) :
    Form (n+1) (2 * d) →ₗ[ℝ] (PoleJetIndex n (2 * d) q → ℝ) :=
  rationalJetMap hq d x U ∘ₗ exponentPolynomial tangentExponent

def projectiveJetEquiv {n d q : ℕ} (hq : q ≤ 2 * d) (x : Fin n → ℝ) (U : ChartFrame n) :
    (PoleJetIndex n (2 * d) q → ℝ) ≃ₗ[ℝ] (PoleJetIndex n (2 * d) q → ℝ) :=
  (jetCoordinatesEquiv hq).trans ((affineJetEquiv x U).trans
    ((quotientJetEquiv _ (rationalDenominator_unit d x U)).trans (jetCoordinatesEquiv hq).symm))

set_option maxHeartbeats 900000 in
private theorem low_block_transform {n d q : ℕ} (hq : q ≤ 2 * d) (x : Fin n → ℝ) (U : ChartFrame n)
    (z : PoleJetIndex n (2 * d) q → ℝ) : rationalJetMap hq d x U (jetPolynomial z) = projectiveJetEquiv hq x U z := by
  let j := (affineJetEquiv x U) (jetCoordinatesEquiv hq z)
  have he := finiteJet_coe j
  apply congrArg (jetCoordinatesEquiv hq).symm
  apply congrArg (quotientJetEquiv _ (rationalDenominator_unit d x U))
  exact he

theorem projectiveTaylorBlock_volume {n d q : ℕ} (hq : q ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Fin n → ℝ) (U : ChartFrame n) (S : Set (PoleJetIndex n (2 * d) q → ℝ)),
      MeasurableSet S → law (n+1) (2 * d) (projectiveTaylorBlock hq x U ⁻¹' S) ≤
        ENNReal.ofReal C * (ENNReal.ofReal |LinearMap.det (projectiveJetEquiv hq x U).symm.toLinearMap| * volume S) := by
  let P (a : MonomialIndex (n+1) (2 * d)) := ∑ i : Fin n, (a.val i.castSucc).val ≤ q
  obtain ⟨C,hC,h⟩ := conditional_block_volume P
  refine ⟨C,hC,?_⟩
  intro x U S hS
  let T := projectiveJetEquiv hq x U
  let shift : ({a // ¬P a} → ℝ) →ₗ[ℝ] (PoleJetIndex n (2 * d) q → ℝ) :=
    rationalJetMap hq d x U ∘ₗ exponentPolynomial (fun a : {a // ¬P a} ↦ tangentExponent a.val)
  have he (G : Form (n+1) (2 * d)) : projectiveTaylorBlock hq x U G =
      T (fun i ↦ G i.val) + shift (fun i ↦ G i.val) := by
    change rationalJetMap hq d x U (∑ a, MvPolynomial.monomial (tangentExponent a) (G a)) = _
    rw [← Fintype.sum_subtype_add_sum_subtype P, map_add]
    change rationalJetMap hq d x U (jetPolynomial (fun i ↦ G i.val)) + _ = _
    rw [low_block_transform]
    rfl
  change law (n+1) (2 * d) {G | projectiveTaylorBlock hq x U G ∈ S} ≤ _
  simp_rw [he]
  exact h T shift shift.continuous_of_finiteDimensional.measurable S hS

end OptimalConvergenceRates.AverageCase.Kostlan
