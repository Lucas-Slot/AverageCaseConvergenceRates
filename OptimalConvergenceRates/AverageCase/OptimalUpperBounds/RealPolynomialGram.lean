import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram

/-! Conversion between real polynomial row squares and Hermitian polynomial Gram matrices. -/

noncomputable section

open Finset Polynomial
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram

def realPoly (p : ℂ[X]) : ℝ[X] := p.sum fun n a ↦ monomial n a.re
def imagPoly (p : ℂ[X]) : ℝ[X] := p.sum fun n a ↦ monomial n a.im

theorem eval_realPoly (p : ℂ[X]) (t : ℝ) : (realPoly p).eval t = (p.eval (t:ℂ)).re := by
  conv_rhs => rw [eval_eq_sum]
  simp [realPoly, Polynomial.sum, eval_finsetSum, eval_monomial, Complex.re_sum, ← Complex.ofReal_pow]
theorem eval_imagPoly (p : ℂ[X]) (t : ℝ) : (imagPoly p).eval t = (p.eval (t:ℂ)).im := by
  conv_rhs => rw [eval_eq_sum]
  simp [imagPoly, Polynomial.sum, eval_finsetSum, eval_monomial, Complex.im_sum, ← Complex.ofReal_pow]

def realColumn {r : ℕ} (v : Column (Fin r)) : Fin (r+r) → ℝ[X] :=
  Fin.addCases (fun i ↦ realPoly (v i)) (fun i ↦ imagPoly (v i))

/-- The real part of a Hermitian polynomial Gram identity on the real axis is
a real polynomial Gram identity. -/
theorem realColumn_gram {r : ℕ} {u v : Column (Fin r)} {p : ℝ[X]}
    (h : gram u v = p.map Complex.ofRealHom) :
    ∑ i, realColumn u i * realColumn v i = p := by
  apply Polynomial.funext
  intro t
  have he := congrArg (fun q : ℂ[X] ↦ (q.eval (t:ℂ)).re) h
  change ((gram u v).eval (t:ℂ)).re = ((p.map Complex.ofRealHom).eval (Complex.ofRealHom t)).re at he
  rw [eval_map_apply] at he
  change ((gram u v).eval (t:ℂ)).re = p.eval t at he
  simp only [gram, eval_finsetSum, eval_mul, Complex.re_sum] at he
  have hr (q : ℂ[X]) : (q.map (starRingEnd ℂ)).eval (t:ℂ) = conj (q.eval (t:ℂ)) := by
    simpa using eval_map_apply (p := q) (starRingEnd ℂ) (t:ℂ)
  simp_rw [hr, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at he
  rw [eval_finsetSum, Fin.sum_univ_add]
  simpa only [realColumn, Fin.addCases_left, Fin.addCases_right, eval_mul, eval_realPoly,
    eval_imagPoly, sum_add_distrib] using he

/-- Two real polynomial squares form the norm of a single complex polynomial. -/
theorem complex_norm_of_two_squares {a u v : ℝ[X]} (h : a = u^2+v^2) :
    ∃ b : ℂ[X], b.map (starRingEnd ℂ)*b = a.map Complex.ofRealHom := by
  let f (p : ℝ[X]) := p.map Complex.ofRealHom
  have hf (p : ℝ[X]) : (f p).map (starRingEnd ℂ) = f p := by
    ext k
    simp [f]
  refine ⟨f u + C Complex.I * f v, ?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,map_C,hf,hf,h,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_pow]
  have hi : C (Complex.I : ℂ)^2 = (-1 : ℂ[X]) := by simp [← map_pow]
  change (f u+C (conj Complex.I)*f v)*(f u+C Complex.I*f v) = (f u)^2+(f v)^2
  rw [Complex.conj_I, map_neg]
  linear_combination -(f v)^2 * hi

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram
