/-
  OptimalConvergenceRates/AverageCase/Kostlan/Evaluation.lean

  Evaluation maps for the shared Kostlan model.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.LawEquivalence

open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace Kostlan

/-- Evaluate a coefficient vector through its associated homogeneous polynomial. -/
def Form.eval {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x G.toMvPolynomial

theorem Form.eval_eq_sum {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) :
    G.eval x = ∑ a, G a * ∏ i, x i ^ (a.1 i).val := by
  simp [Form.eval, Form.toMvPolynomial, monomial]

@[simp]
theorem Form.eval_zero {n D : ℕ} (x : Fin n → ℝ) :
    (0 : Form n D).eval x = 0 := by
  simp [Form.eval]

theorem Form.eval_add {n D : ℕ} (G H : Form n D) (x : Fin n → ℝ) :
    (G + H).eval x = G.eval x + H.eval x := by
  simp [Form.eval, Form.toMvPolynomial, add_mul, Finset.sum_add_distrib]

theorem Form.eval_smul {n D : ℕ} (c : ℝ) (G : Form n D) (x : Fin n → ℝ) :
    (c • G).eval x = c * G.eval x := by
  rw [Form.eval, Form.toMvPolynomial_smul, map_mul, eval_C]
  rfl

/-- Evaluation in standard Gaussian coordinates. This is coefficient-linear and uses every
degree-`D` monomial coordinate. -/
def evalStandard {n D : ℕ} (z : StandardCoeff n D) (x : Fin n → ℝ) : ℝ :=
  (standardToForm z).eval x

theorem evalStandard_eq_sum {n D : ℕ} (z : StandardCoeff n D) (x : Fin n → ℝ) :
    evalStandard z x =
      ∑ a, Real.sqrt (variance a : ℝ) * z a * ∏ i, x i ^ (a.1 i).val := by
  simp [evalStandard, Form.eval_eq_sum, standardToForm]

end Kostlan
end AverageCase
end OptimalConvergenceRates

end
