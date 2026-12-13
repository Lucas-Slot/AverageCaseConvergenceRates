import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

/-! Finite Taylor blocks and division by an analytic denominator with nonzero constant term. -/

noncomputable section

open MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

abbrev JetSpace (n q : ℕ) := restrictTotalDegree (Fin n) ℝ q

def finiteJet (n q : ℕ) : MvPowerSeries (Fin n) ℝ →ₗ[ℝ] JetSpace n q :=
  (MvPowerSeries.truncTotal (q+1)).codRestrict _ (fun p ↦ (mem_restrictTotalDegree _ _ _).mpr
    (Nat.le_of_lt_succ (MvPowerSeries.totalDegree_truncTotal_lt p (Nat.succ_ne_zero q))))

theorem finiteJet_coe {n q : ℕ} (p : JetSpace n q) : finiteJet n q (p.val : MvPowerSeries _ ℝ) = p := by
  apply Subtype.ext
  exact (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero q)).mpr
    (Nat.lt_succ_of_le ((mem_restrictTotalDegree _ _ _).mp p.property))

private theorem finiteJet_mul_truncated {n q : ℕ} (a b : MvPowerSeries (Fin n) ℝ) :
    finiteJet n q (a*(finiteJet n q b).val) = finiteJet n q (a*b) := by
  apply Subtype.ext
  apply MvPolynomial.ext
  intro x
  change ((a*((b.truncTotal (q+1)):MvPowerSeries _ ℝ)).truncTotal (q+1)).coeff x =
    ((a*b).truncTotal (q+1)).coeff x
  rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hx
  · rw [← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul a _ hx,
      ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul a b hx]
    have h := congrArg Subtype.val (finiteJet_coe (finiteJet n q b))
    change MvPowerSeries.truncTotal (q+1) ((b.truncTotal (q+1)):MvPowerSeries _ ℝ) = b.truncTotal (q+1) at h
    rw [h]
  · rfl

/-- Multiply Taylor polynomials and discard precisely the terms above the specified total degree. -/
def jetMul {n q : ℕ} (a : MvPowerSeries (Fin n) ℝ) : JetSpace n q →ₗ[ℝ] JetSpace n q where
  toFun p := finiteJet n q (a*(p.val : MvPowerSeries _ ℝ))
  map_add' x y := by simp [Submodule.coe_add, MvPolynomial.coe_add, mul_add]
  map_smul' t p := by simp [Submodule.coe_smul, MvPolynomial.coe_smul, mul_smul_comm]

theorem jetMul_apply {n q : ℕ} (a : MvPowerSeries (Fin n) ℝ) (p : JetSpace n q) :
    jetMul a p = finiteJet n q (a * (p.val : MvPowerSeries (Fin n) ℝ)) := rfl

theorem jetMul_comp {n q : ℕ} (a b : MvPowerSeries (Fin n) ℝ) (p : JetSpace n q) :
    jetMul a (jetMul b p) = jetMul (a*b) p := by
  simp only [jetMul_apply, finiteJet_mul_truncated, mul_assoc]

@[simp] theorem jetMul_one {n q : ℕ} (p : JetSpace n q) : jetMul 1 p = p := by
  change finiteJet n q (1*(p.val : MvPowerSeries _ ℝ)) = p
  rw [one_mul, finiteJet_coe]

/-- Passing between a numerator jet and the true quotient jet is a linear equivalence
in every finite order. Its inverse multiplies by the original denominator. -/
def quotientJetEquiv {n q : ℕ} (a : MvPowerSeries (Fin n) ℝ) (ha : a.constantCoeff ≠ 0) :
    JetSpace n q ≃ₗ[ℝ] JetSpace n q where
  toLinearMap := jetMul a⁻¹
  invFun := jetMul a
  left_inv p := by
    change jetMul a (jetMul a⁻¹ p) = p
    rw [jetMul_comp,MvPowerSeries.mul_inv_cancel _ ha, jetMul_one]
  right_inv p := by
    change jetMul a⁻¹ (jetMul a p) = p
    rw [jetMul_comp,mul_comm,MvPowerSeries.mul_inv_cancel _ ha, jetMul_one]

end OptimalConvergenceRates.AverageCase.Kostlan
