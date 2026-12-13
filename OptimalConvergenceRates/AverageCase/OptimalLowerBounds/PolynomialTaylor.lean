import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The second Taylor polynomial on all radial lines is one multivariate quadratic. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

/-- Scalar polynomial obtained by restricting a multivariate polynomial to a line through zero. -/
private def radialPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Polynomial ℝ :=
  ∑ j ∈ range (p.totalDegree+1), Polynomial.monomial j (eval x (homogeneousComponent j p))

private theorem coeff_radialPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (j : ℕ) :
    (radialPolynomial p x).coeff j = eval x (homogeneousComponent j p) := by
  classical
  by_cases hj : j < p.totalDegree + 1
  · simp [radialPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj]
  · have hh := homogeneousComponent_eq_zero j p (by omega)
    simp [radialPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj, hh]

private theorem eval_radialPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    (radialPolynomial p x).eval t = eval (fun i ↦ t * x i) p := by
  calc
    _ = ∑ j ∈ range (p.totalDegree+1), t^j * eval x (homogeneousComponent j p) := by
      simp [radialPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]
    _ = eval (fun i ↦ t * x i) (∑ j ∈ range (p.totalDegree+1), homogeneousComponent j p) := by
      rw [map_sum]
      exact sum_congr rfl fun j _ ↦
        (Kostlan.eval_scaled_argument (homogeneousComponent_isHomogeneous j p) x t).symm
    _ = _ := by rw [sum_homogeneousComponent]

/-- Retain all terms of degrees zero, one, and two. -/
def quadraticPart {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ range 3, homogeneousComponent j p

theorem quadraticPart_degree {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (quadraticPart p).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun j hj ↦ (homogeneousComponent_isHomogeneous j p).totalDegree_le.trans
    (by have := mem_range.mp hj; omega)

theorem eval_quadraticPart_line {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    let f := fun u : ℝ ↦ eval (fun i ↦ u*x i) p
    eval (fun i ↦ t*x i) (quadraticPart p) = f 0 + t*deriv f 0 + t^2/2*iteratedDeriv 2 f 0 := by
  intro f
  let q := radialPolynomial p x
  have he : f = fun u ↦ q.eval u := funext fun u ↦ (eval_radialPolynomial p x u).symm
  have hd : deriv f = fun u ↦ q.derivative.eval u := by rw [he]; funext u; exact q.deriv
  have hd2 : iteratedDeriv 2 f 0 = q.derivative.derivative.eval 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, Polynomial.deriv]
  rw [hd2, hd, he]
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add]
  simp only [q, coeff_radialPolynomial]
  unfold quadraticPart
  rw [map_sum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp_rw [Kostlan.eval_scaled_argument (homogeneousComponent_isHomogeneous _ p)]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
