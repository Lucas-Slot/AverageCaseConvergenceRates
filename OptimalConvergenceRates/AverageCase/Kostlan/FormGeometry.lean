import OptimalConvergenceRates.AverageCase.Kostlan.Basic

/-! Conversion between fixed-degree forms and homogeneous polynomials and scaling of the argument. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.Kostlan

/-- Ordinary monomial coordinates of the homogeneous component of degree `D`. -/
def Form.ofPolynomial {n : ℕ} (D : ℕ) (p : MvPolynomial (Fin n) ℝ) : Form n D :=
  fun a ↦ p.coeff (monomialFinsupp a)

@[simp] theorem Form.ofPolynomial_toMvPolynomial {n D : ℕ} (G : Form n D) :
    Form.ofPolynomial D G.toMvPolynomial = G := by
  ext a
  exact G.coeff_toMvPolynomial a

theorem Form.toMvPolynomial_ofPolynomial {n D : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous D) : (Form.ofPolynomial D p).toMvPolynomial = p := by
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = D
  · have hs : ∑ i, e i = D := (Finsupp.degree_eq_sum e).symm.trans he
    have hi (i : Fin n) : e i ≤ D := hs ▸ single_le_sum (f := fun j ↦ e j)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    let a : MonomialIndex n D := ⟨fun i ↦ ⟨e i, Nat.lt_succ_of_le (hi i)⟩, hs⟩
    have ha : monomialFinsupp a = e := by ext i; simp [a]
    rw [← ha, Form.coeff_toMvPolynomial]
    rfl
  · rw [((Form.ofPolynomial D p).toMvPolynomial_isHomogeneous).coeff_eq_zero he,
      hp.coeff_eq_zero he]

/-- Scaling all variables in a homogeneous objective multiplies its value by the
degree power, including at the origin. -/
theorem eval_scaled_argument {n D : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous D) (x : Fin n → ℝ) (t : ℝ) :
    eval (fun i ↦ t * x i) p = t ^ D * eval x p := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e.degree = D := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp he) (hp.coeff_eq_zero hn)
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, hdeg]
  ring

end OptimalConvergenceRates.AverageCase.Kostlan
