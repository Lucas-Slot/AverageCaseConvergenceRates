import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinarySOS
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reduction of a nonnegative ternary quartic with a pole zero to a planar polynomial pencil. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def pencilCoeff (p : MvPolynomial (Fin 3) ℝ) (k : ℕ) : ℝ[X] :=
  ∑ e ∈ p.support, if e 2 = k then C (p.coeff e)*X^(e 0) else 0

private theorem degrees_sum {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4)
    {e : Fin 3 →₀ ℕ} (he : e ∈ p.support) : e 0+e 1+e 2=4 := by
  have hh := hd.degree_eq_sum_deg_support he
  rw [← Fin.sum_univ_three, ← Finsupp.degree_eq_sum]
  exact hh.symm

private theorem pencilCoeff_degree {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4) (k : ℕ) :
    (pencilCoeff p k).natDegree ≤ 4-k := by
  apply natDegree_sum_le_of_forall_le
  intro e he
  have hh := degrees_sum hd he
  split_ifs with h
  · apply (natDegree_C_mul_le ..).trans
    simp
    omega
  · simp

private theorem eval_pencilCoeff {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4) (x z : ℝ) :
    MvPolynomial.eval ![x,1,z] p = ∑ k ∈ range 5, (pencilCoeff p k).eval x*z^k := by
  rw [MvPolynomial.eval_eq']
  simp_rw [pencilCoeff, eval_finsetSum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hh := degrees_sum hd he
  rw [sum_eq_single (e 2)]
  · simp [Finsupp.prod_fintype, Fin.prod_univ_three, mul_assoc]
  · intro j hj hne
    simp [Ne.symm hne]
  · intro h
    exfalso
    exact h (mem_range.mpr (by omega))

private theorem pencilCoeff_four {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4)
    (hzero : MvPolynomial.eval ![0,0,1] p = 0) (t : ℝ) : (pencilCoeff p 4).eval t = 0 := by
  rw [← hzero, MvPolynomial.eval_eq', pencilCoeff, eval_finsetSum]
  apply sum_congr rfl
  intro e he
  have hh := degrees_sum hd he
  by_cases h : e 2 = 4
  · have h₀ : e 0 = 0 := by omega
    have h₁ : e 1 = 0 := by omega
    simp [h,h₀,h₁,Finsupp.prod_fintype, Fin.prod_univ_three]
  · rcases (show e 0 ≠ 0 ∨ e 1 ≠ 0 by omega) with h₀ | h₁ <;>
      simp [h, *, Finsupp.prod_fintype, Fin.prod_univ_three]

/-- At each tangent argument the cubic term vanishes. A nonnegative polynomial
of degree at most three has two square roots of degree at most one. -/
private theorem cubicTerm_zero {a b c d : ℝ} (h : ∀ z, 0 ≤ a+b*z+c*z^2+d*z^3) : d = 0 := by
  let q : ℝ[X] := C a+C b*X+C c*X^2+C d*X^3
  have hq : q.natDegree ≤ 3 := by
    dsimp [q]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · simp
        · exact (natDegree_C_mul_le ..).trans (by simp)
      · exact (natDegree_C_mul_le ..).trans (by simp)
    · exact (natDegree_C_mul_le ..).trans (by simp)
  obtain ⟨u,v,he,hu,hv⟩ := univariate_two_squares (p := q) (fun z ↦ by simpa [q] using h z)
  have hdeg : q.natDegree ≤ 2 := by
    rw [he]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_pow_le.trans (by omega)
    · exact natDegree_pow_le.trans (by omega)
  simpa [q, coeff_C_mul, coeff_X_pow] using coeff_eq_zero_of_natDegree_lt (show q.natDegree < 3 by omega)

theorem quartic_pencil_at_zero {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4)
    (hzero : MvPolynomial.eval ![0,0,1] p = 0) (hn : ∀ x, 0 ≤ MvPolynomial.eval x p) :
    ∃ a b c : ℝ[X], a.natDegree ≤ 2 ∧ b.natDegree ≤ 3 ∧ c.natDegree ≤ 4 ∧
      (∀ x z, MvPolynomial.eval ![x,1,z] p = a.eval x*z^2+2*b.eval x*z+c.eval x) ∧
      (∀ x, 0 ≤ a.eval x) ∧ (∀ x, 0 ≤ c.eval x) ∧ (∀ x, 0 ≤ (a*c-b^2).eval x) := by
  let a := pencilCoeff p 2
  let b := C (1/2:ℝ)*pencilCoeff p 1
  let c := pencilCoeff p 0
  have H (x z : ℝ) : MvPolynomial.eval ![x,1,z] p = (pencilCoeff p 0).eval x +
      (pencilCoeff p 1).eval x*z + (pencilCoeff p 2).eval x*z^2 + (pencilCoeff p 3).eval x*z^3 := by
    rw [eval_pencilCoeff hd]
    simp [sum_range_succ, pencilCoeff_four hd hzero]
  have hform (x z : ℝ) : MvPolynomial.eval ![x,1,z] p = a.eval x*z^2+2*b.eval x*z+c.eval x := by
    rw [H,cubicTerm_zero (fun t ↦ (hn ![x,1,t]).trans_eq (H x t))]
    simp [a,b,c]
    ring
  have hpos (x z : ℝ) : 0 ≤ a.eval x*z^2+2*b.eval x*z+c.eval x := (hn _).trans_eq (hform x z)
  have hc (x : ℝ) : 0 ≤ c.eval x := by simpa using hpos x 0
  have hdet (x : ℝ) : 0 ≤ a.eval x*c.eval x-(b.eval x)^2 := by
    have hh := discrim_le_zero (a := a.eval x) (b := 2*b.eval x) (c := c.eval x)
      (fun z ↦ by simpa [sq] using hpos x z)
    dsimp [discrim] at hh
    nlinarith
  refine ⟨a,b,c,pencilCoeff_degree hd 2,(natDegree_C_mul_le ..).trans (pencilCoeff_degree hd 1),
    pencilCoeff_degree hd 0,hform,?_,hc,fun x ↦ by simpa using hdet x⟩
  intro x
  rcases (hc x).eq_or_lt with hz | hp
  · have h1 := hpos x 1
    have h2 := hpos x (-1)
    rw [← hz] at h1 h2
    linarith
  · exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (sub_nonneg.mp (hdet x))) hp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
