import OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.SchmudgenDescent

/-!
# Product-circle SOS descent to the cube

Polynomial sum-of-squares identities on a product of circles descend directly to the
canonical cube preordering, preserving the square roots and their degree budgets.
-/

open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace StretchedExponentialConvergence

open QuarticConvergence

variable {n k N : ℕ} {p : MvPolynomial (Fin n) ℝ}

/-- A sum-of-squares identity on the product of circles becomes an exact polynomial
identity after averaging over the signs of the second coordinates. -/
theorem eq_sum_circleParityPreorderingPolynomial_of_productCircleSOS
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hidentity : ∀ z ∈ ProductCircle n,
      MvPolynomial.eval (fun i ↦ z (i, false)) p =
        ∑ a, (MvPolynomial.eval z (P a)) ^ 2) :
    p = ∑ a, circleParityPreorderingPolynomial (P a) := by
  classical
  apply sub_eq_zero.mp
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_openCube 1 zero_lt_one
  intro x hx
  have hxclosed : ∀ i, |x i| ≤ 1 := fun i ↦ (hx i).le
  have hscaled :
      (2 : ℝ) ^ n * MvPolynomial.eval x p =
        (2 : ℝ) ^ n *
          MvPolynomial.eval x (∑ a, circleParityPreorderingPolynomial (P a)) := by
    calc
      (2 : ℝ) ^ n * MvPolynomial.eval x p =
          ∑ eps : Fin n → Bool, MvPolynomial.eval x p := by simp
      _ = ∑ eps : Fin n → Bool, ∑ a,
            (MvPolynomial.eval (signedCirclePoint x eps) (P a)) ^ 2 := by
        apply Fintype.sum_congr
        intro eps
        simpa only [signedCirclePoint_first] using
          hidentity (signedCirclePoint x eps)
            (signedCirclePoint_mem_productCircle x eps hxclosed)
      _ = ∑ a, ∑ eps : Fin n → Bool,
            (MvPolynomial.eval (signedCirclePoint x eps) (P a)) ^ 2 := by
        rw [Finset.sum_comm]
      _ = ∑ a, (2 : ℝ) ^ n *
            MvPolynomial.eval x (circleParityPreorderingPolynomial (P a)) := by
        apply Fintype.sum_congr
        intro a
        exact sum_signedCircle_eval_sq (P a) x hxclosed
      _ = (2 : ℝ) ^ n *
            MvPolynomial.eval x (∑ a, circleParityPreorderingPolynomial (P a)) := by
        rw [map_sum, Finset.mul_sum]
  have hpowpos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  simp only [map_sub]
  nlinarith

/-- Product-circle roots of total degree at most `k` give a cube witness of full
weighted degree at most `2*k`. Its roots are the original roots' parity components. -/
def productCircleSOS_to_boxPreorderingRootWitness
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ a, (P a).totalDegree ≤ k)
    (hidentity : ∀ z ∈ ProductCircle n,
      MvPolynomial.eval (fun i ↦ z (i, false)) p =
        ∑ a, (MvPolynomial.eval z (P a)) ^ 2) :
    BoxPreorderingRootWitness p (2 * k) := by
  classical
  apply BoxPreorderingRootWitness.ofWeighted (fun _ ↦ N)
    (fun J a ↦ circleParityComponent (P a) J)
  · exact (eq_sum_circleParityPreorderingPolynomial_of_productCircleSOS P hidentity).trans
      (sum_circleParityPreorderingPolynomial P)
  · intro J a
    rcases circleParityComponent_eq_zero_or_totalDegree_add_card_le (P a) J with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (hdegree a))

/-- Direct product-circle SOS descent into the existing box preordering. The order
`2*k` measures the total degree of each weighted square term. -/
theorem productCircleSOS_to_boxPreordering
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ a, (P a).totalDegree ≤ k)
    (hidentity : ∀ z ∈ ProductCircle n,
      MvPolynomial.eval (fun i ↦ z (i, false)) p =
        ∑ a, (MvPolynomial.eval z (P a)) ^ 2) :
    p ∈ BoxPreordering n (2 * k) :=
  (productCircleSOS_to_boxPreorderingRootWitness P hdegree hidentity).toBoxPreordering

/-- The degree conversion used for trigonometric roots supported in `[-s,s]^n`:
paired-coordinate roots of degree at most `n*s` give a cube witness of order `2*n*s`. -/
def productCircleSOS_to_boxPreorderingRootWitness_of_degree_le_mul {s : ℕ}
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ a, (P a).totalDegree ≤ n * s)
    (hidentity : ∀ z ∈ ProductCircle n,
      MvPolynomial.eval (fun i ↦ z (i, false)) p =
        ∑ a, (MvPolynomial.eval z (P a)) ^ 2) :
    BoxPreorderingRootWitness p (2 * n * s) := by
  simpa only [Nat.mul_assoc] using
    productCircleSOS_to_boxPreorderingRootWitness P hdegree hidentity

/-- The degree conversion used for trigonometric roots supported in `[-s,s]^n`:
paired-coordinate roots of degree at most `n*s` give cube order `2*n*s`. -/
theorem productCircleSOS_to_boxPreordering_of_degree_le_mul {s : ℕ}
    (P : Fin N → MvPolynomial (CubeCircleVar n) ℝ)
    (hdegree : ∀ a, (P a).totalDegree ≤ n * s)
    (hidentity : ∀ z ∈ ProductCircle n,
      MvPolynomial.eval (fun i ↦ z (i, false)) p =
        ∑ a, (MvPolynomial.eval z (P a)) ^ 2) :
    p ∈ BoxPreordering n (2 * n * s) := by
  simpa only [Nat.mul_assoc] using productCircleSOS_to_boxPreordering P hdegree hidentity

end StretchedExponentialConvergence
end OptimalConvergenceRates

end
