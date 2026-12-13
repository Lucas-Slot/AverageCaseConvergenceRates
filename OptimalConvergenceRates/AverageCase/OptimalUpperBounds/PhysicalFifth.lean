import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-! The physical fifth on the stationary parabola and the missing straight fifth
for a quartic rational chart. Coefficients here use ordinary Taylor normalization. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- In ambient degree four, the pure fifth is already determined by the four
lower positive-order coefficients and the chart denominator. -/
theorem quartic_quotient_fifth (N D : Polynomial ℝ) (hN : N.natDegree ≤ 4)
    (hD : D.natDegree ≤ 4) (h₀ : D.coeff 0 ≠ 0) :
    let S := (D : PowerSeries ℝ)⁻¹*(N : PowerSeries ℝ)
    PowerSeries.coeff 5 S = -((D.coeff 1 * PowerSeries.coeff 4 S) +
      (D.coeff 2 * PowerSeries.coeff 3 S) + (D.coeff 3 * PowerSeries.coeff 2 S) +
      (D.coeff 4 * PowerSeries.coeff 1 S)) / D.coeff 0 := by
  intro S
  have he : (D : PowerSeries ℝ) * S = N := by
    change (D : PowerSeries ℝ) * ((D : PowerSeries ℝ)⁻¹ * N) = N
    rw [← mul_assoc,PowerSeries.mul_inv_cancel,one_mul]
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using h₀
  have h := congrArg (PowerSeries.coeff 5) he
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    PowerSeries.coeff i (D : PowerSeries ℝ) * PowerSeries.coeff j S) 5] at h
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceSub, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show N.natDegree < 5 by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (show D.natDegree < 5 by omega),zero_mul,add_zero] at h
  apply (eq_div_iff h₀).mpr
  linarith

/-- Substitution of a quadratic graph in the two coordinates `(v,h)` sends only
the slots `(5,0)`, `(3,1)`, and `(1,2)` to the fifth coefficient. Taking the hard
axis in the direction of the bend incorporates its length in `b`. -/
theorem parabola_fifth (P : Polynomial (Polynomial ℝ)) (b : ℝ) :
    (P.eval (C b * X^2)).coeff 5 = (P.coeff 0).coeff 5 +
      b * (P.coeff 1).coeff 3 + b^2 * (P.coeff 2).coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add,coeff_add,hp,hq]
    ring
  | monomial k p =>
    rw [eval_monomial,mul_pow,← C_pow,← pow_mul,← mul_assoc,Polynomial.coeff_mul_X_pow']
    by_cases h : k ≤ 2
    · interval_cases k <;> simp [Polynomial.coeff_monomial,Polynomial.coeff_mul_C] <;> try ring
      rw [← C_pow,Polynomial.coeff_mul_C,mul_comm]
    · have h' : ¬2*k ≤ 5 := by omega
      have hk₀ : k ≠ 0 := by omega
      have hk₁ : k ≠ 1 := by omega
      have hk₂ : k ≠ 2 := by omega
      simp [Polynomial.coeff_monomial,hk₀,hk₁,hk₂,Ne.symm hk₀,Ne.symm hk₁,Ne.symm hk₂,
        ←mul_assoc,Polynomial.coeff_mul_X_pow',h']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
