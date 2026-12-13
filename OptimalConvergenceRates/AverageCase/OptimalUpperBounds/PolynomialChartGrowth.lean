import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticLineBounds
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Complex growth of a bounded-degree real polynomial on an inner chart cube,
obtained by restricting to the complex line joining its real and imaginary parts. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def polynomialLine {𝕜 : Type*} [Field 𝕜] {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (φ : ℝ →+* 𝕜) (u v : Fin n → 𝕜) : Polynomial 𝕜 :=
  ∑ e ∈ p.support, Polynomial.C (φ (p.coeff e)) *
    ∏ i : Fin n, (Polynomial.C (u i) + Polynomial.C (v i)*Polynomial.X)^(e i)

theorem polynomialLine_eval {𝕜 : Type*} [Field 𝕜] {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (φ : ℝ →+* 𝕜) (u v : Fin n → 𝕜) (z : 𝕜) :
    (polynomialLine p φ u v).eval z = MvPolynomial.eval₂Hom φ (fun i ↦ u i+z*v i) p := by
  conv_rhs => rw [p.as_sum]
  simp only [polynomialLine,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    map_sum,MvPolynomial.eval₂Hom_monomial]
  apply sum_congr rfl
  intro e _
  rw [Finsupp.prod_fintype]
  · simp [mul_comm]
  · simp

theorem polynomialLine_degree {𝕜 : Type*} [Field 𝕜] {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (φ : ℝ →+* 𝕜) (u v : Fin n → 𝕜) :
    (polynomialLine p φ u v).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (MvPolynomial.le_totalDegree he)
  change _ ≤ e.degree
  rw [Finsupp.degree_eq_sum]
  apply sum_le_sum
  intro i _
  apply (Polynomial.natDegree_pow_le ..).trans
  have H := Polynomial.natDegree_add_le (Polynomial.C (u i)) (Polynomial.C (v i)*Polynomial.X)
  have Hv : (Polynomial.C (v i)*Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le ..).trans (by simp)
  have H' := H.trans (max_le (by simp : (Polynomial.C (u i)).natDegree ≤ 1) Hv)
  simpa using Nat.mul_le_mul_left (e i) H'

theorem polynomial_chart_complex_growth {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hd : p.totalDegree ≤ d)
    {M R : ℝ} (hR : 0 ≤ R) (hb : ∀ x : Fin n → ℝ, ‖x‖ ≤ 2*R → |MvPolynomial.eval x p| ≤ M)
    {z : Fin n → ℂ} (hz : ‖z‖ ≤ R) :
    ‖MvPolynomial.eval₂Hom Complex.ofRealHom z p‖ ≤ M*3^d := by
  let u (i : Fin n) : ℂ := (z i).re
  let v (i : Fin n) : ℂ := (z i).im
  let P := polynomialLine p Complex.ofRealHom u v
  have H (t : ℝ) (ht : |t| ≤ 1) : ‖P.eval (t:ℂ)‖ ≤ M := by
    let x (i : Fin n) : ℝ := (z i).re+t*(z i).im
    have hh (i : Fin n) : ‖z i‖ ≤ R := (norm_le_pi_norm z i).trans hz
    have hx : ‖x‖ ≤ 2*R := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      change |(z i).re+t*(z i).im| ≤ _
      apply (abs_add_le ..).trans
      rw [abs_mul]
      linarith [(Complex.abs_re_le_norm _).trans (hh i),
        (mul_le_of_le_one_left (abs_nonneg _) ht).trans ((Complex.abs_im_le_norm _).trans (hh i))]
    have he : P.eval (t:ℂ) = (MvPolynomial.eval x p : ℂ) := by
      rw [show P.eval (t:ℂ) = _ from polynomialLine_eval p _ u v _]
      change _ = Complex.ofRealHom (MvPolynomial.eval₂Hom (RingHom.id ℝ) x p)
      rw [MvPolynomial.map_eval₂Hom]
      apply congrArg (fun y ↦ MvPolynomial.eval₂Hom Complex.ofRealHom y p)
      funext i
      simp [x,u,v]
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hb x hx
  have h := scalar_interval_growth ((polynomialLine_degree p _ u v).trans hd) H Complex.I
  have he : P.eval Complex.I = MvPolynomial.eval₂Hom Complex.ofRealHom z p := by
    rw [show P.eval Complex.I = _ from polynomialLine_eval p _ u v _]
    congr 2
    funext i
    simpa [u,v,mul_comm] using (Complex.re_add_im (z i))
  rw [← he]
  norm_num [P] at h ⊢
  exact h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
