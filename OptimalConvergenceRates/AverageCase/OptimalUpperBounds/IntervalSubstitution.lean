import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Polynomial substitution on the real line and the half-angle decomposition on an interval. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

section Substitution
variable {𝕜 : Type*} [Field 𝕜]

def homogeneousSubst (n : ℕ) (p l r : 𝕜[X]) : 𝕜[X] :=
  ∑ k ∈ range (n+1), C (p.coeff k)*l^k*r^(n-k)

theorem homogeneousSubst_degree (n d : ℕ) (p l r : 𝕜[X]) (hl : l.natDegree ≤ d) (hr : r.natDegree ≤ d) :
    (homogeneousSubst n p l r).natDegree ≤ n*d := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_mul_le.trans
  have h1 := (natDegree_C_mul_le (p.coeff k) (l^k)).trans
    ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left k hl))
  have h2 : (r^(n-k)).natDegree ≤ (n-k)*d := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hr)
  calc _ ≤ k*d+(n-k)*d := Nat.add_le_add h1 h2
       _ = _ := by rw [← Nat.add_mul]; congr 1; have := mem_range.mp hk; omega

private theorem scale_term {x y : 𝕜} (hy : y ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    (x/y)^k * y^n = x^k*y^(n-k) := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hk,pow_add]
  rw [div_pow]
  field_simp

theorem eval_homogeneousSubst {n : ℕ} (p l r : 𝕜[X]) (hp : p.natDegree ≤ n) (t : 𝕜)
    (hr : r.eval t ≠ 0) : (homogeneousSubst n p l r).eval t =
      p.eval (l.eval t/r.eval t)*(r.eval t)^n := by
  rw [homogeneousSubst,eval_finsetSum,eval_eq_sum_range' (show p.natDegree < n+1 by omega),sum_mul]
  apply sum_congr rfl
  intro k hk
  have h := scale_term (x := l.eval t) hr (show k ≤ n by have := mem_range.mp hk; omega)
  simp only [eval_mul,eval_pow,eval_C,mul_assoc]
  rw [h]

end Substitution

private def halfMonomial (d k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C (p.coeff k) * (C (1/2:ℝ)*(1-X))^(k/2) * (C (1/2:ℝ)*(1+X))^((2*d-k)/2)

/-- The even and odd parts of a homogenized polynomial of even degree.
On the circle the odd part is multiplied by the product of the half-angle coordinates. -/
theorem halfAngleDecomposition (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 2*d) :
    ∃ P Q : ℝ[X], P.natDegree ≤ d ∧ Q.natDegree ≤ d-1 ∧ ∀ x u v : ℝ,
      u ≠ 0 → u^2=(1+x)/2 → v^2=(1-x)/2 →
      p.eval (v/u)*u^(2*d) = P.eval x + v*u*Q.eval x := by
  let T (k : ℕ) := halfMonomial d k p
  let P := ∑ k ∈ range (2*d+1), if k%2=0 then T k else 0
  let Q := ∑ k ∈ range (2*d+1), if k%2=0 then 0 else T k
  have hleft : (C (1/2:ℝ)*(1-X)).natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans (natDegree_sub_le .. |>.trans (by simp))
  have hright : (C (1/2:ℝ)*(1+X)).natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans (natDegree_add_le .. |>.trans (by simp))
  have hT (k : ℕ) : (T k).natDegree ≤ k/2 + (2*d-k)/2 := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add
    · exact (natDegree_C_mul_le ..).trans ((natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left (k/2) hleft))
    · exact (natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left ((2*d-k)/2) hright)
  refine ⟨P,Q,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk' : k ≤ 2*d := by simpa using mem_range.mp hk
    split_ifs
    · exact (hT k).trans (by omega)
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk' : k ≤ 2*d := by simpa using mem_range.mp hk
    split_ifs with h
    · simp
    · exact (hT k).trans (by omega)
  intro x u v hu hu2 hv2
  rw [eval_eq_sum_range' (show p.natDegree < 2*d+1 by omega),sum_mul]
  dsimp only [P,Q]
  rw [eval_finsetSum,eval_finsetSum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ 2*d := by simpa using mem_range.mp hk
  have h := scale_term (x := v) hu hk'
  have hT₀ : (T k).eval x = p.coeff k * v^(2*(k/2)) * u^(2*((2*d-k)/2)) := by
    dsimp [T,halfMonomial]
    simp only [eval_mul,eval_pow,eval_C,eval_sub,eval_X,eval_one,eval_add]
    rw [show (1/2:ℝ)*(1-x)=v^2 by linarith, show (1/2:ℝ)*(1+x)=u^2 by linarith,
      ← pow_mul, ← pow_mul]
  rw [mul_assoc, h]
  by_cases hpar : k%2=0
  · simp only [hpar, if_true, eval_zero,mul_zero,add_zero,hT₀]
    rw [show 2*(k/2)=k by omega, show 2*((2*d-k)/2)=2*d-k by omega]
    ring
  · simp only [hpar, if_false, eval_zero,zero_add,hT₀]
    have hodd : v^k = v^(2*(k/2))*v := by rw [← pow_succ]; congr 1; omega
    have hodd' : u^(2*d-k) = u^(2*((2*d-k)/2))*u := by rw [← pow_succ]; congr 1; omega
    rw [hodd,hodd']; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
