import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.GeometryInvariant
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCritical
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Homogeneous derivative identities for the radial sphere extension -/

noncomputable section

open MvPolynomial Finset
open scoped BigOperators

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds QuarticConvergence SphereBallTransfers

variable {n D d : ℕ}

theorem homogeneous_eval_const_mul {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous D) (c : ℝ) (x : Fin n → ℝ) :
    eval (fun i ↦ c * x i) p = c ^ D * eval x p := by
  classical
  simp only [MvPolynomial.eval_eq', mul_pow, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have haD : ∑ i, a i = D := by
    simpa [MvPolynomial.IsHomogeneous, MvPolynomial.IsWeightedHomogeneous,
      Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype] using
        hp (MvPolynomial.mem_support_iff.mp ha)
  rw [Finset.prod_pow_eq_pow_sum, haD]
  ring

theorem homogeneous_hessian_const_mul {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous D) (c : ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    eval (fun k ↦ c * x k) (pderiv j (pderiv i p)) =
      c ^ (D - 2) * eval x (pderiv j (pderiv i p)) := by
  simpa [Nat.sub_sub] using homogeneous_eval_const_mul hp.pderiv.pderiv c x

theorem form_radialDerivative_eq (G : Form n D) (x : Fin n → ℝ) :
    G.radialDerivative x = (D : ℝ) * G.eval x := by
  have h := congrArg (eval x) G.toMvPolynomial_isHomogeneous.sum_X_mul_pderiv
  simpa [Form.radialDerivative, Form.ambientGradient, dot, Form.eval,
    nsmul_eq_mul] using h

theorem form_hessian_mul_radial (G : Form n D) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, G.ambientHessian x i j * x j) =
      ((D - 1 : ℕ) : ℝ) * G.ambientGradient x i := by
  have h := congrArg (eval x)
    (G.toMvPolynomial_isHomogeneous.pderiv (i := i)).sum_X_mul_pderiv
  simpa [Form.ambientHessian, Form.ambientGradient, nsmul_eq_mul, mul_comm] using h

theorem pderiv_sphereQuadratic (i : Fin n) :
    pderiv i (sphereQuadratic n) = 2 * X i := by
  classical
  simp [sphereQuadratic, pderiv_X, Pi.single_apply]

theorem eval_pderiv_sqRadius_pow {x : Fin n → ℝ} (hx : x ∈ sphereSet n)
    (i j : Fin n) :
    eval x (pderiv j (pderiv i (sphereQuadratic n ^ d))) =
      4 * (d : ℝ) * (d - 1 : ℕ) * x i * x j +
        2 * (d : ℝ) * (if i = j then 1 else 0) := by
  classical
  have hxq : eval x (sphereQuadratic n) = 1 := hx
  have htwo : pderiv j (2 : MvPolynomial (Fin n) ℝ) = 0 :=
    (pderiv j).map_natCast 2
  simp only [pderiv_pow, pderiv_mul, map_add, map_mul, map_pow,
    pderiv_sphereQuadratic, pderiv_X, Pi.single_apply, eval_X, hxq, one_pow, mul_one]
  split_ifs <;> simp [htwo] <;> ring

theorem sphereQuadratic_isHomogeneous (n : ℕ) :
    (sphereQuadratic n).IsHomogeneous 2 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  simpa using (MvPolynomial.isHomogeneous_X (R := ℝ) i).pow 2

theorem eval_pderiv_radialPenalty (x : Fin n → ℝ) (i j : Fin n) :
    eval x (pderiv j (pderiv i (sphereRelation n ^ 2))) =
      8 * x i * x j +
        4 * ((∑ k, x k ^ 2) - 1) * (if i = j then 1 else 0) := by
  classical
  have htwo : pderiv j (2 : MvPolynomial (Fin n) ℝ) = 0 :=
    (pderiv j).map_natCast 2
  simp only [sphereRelation, pderiv_pow, pderiv_mul, map_sub, map_add, map_mul,
    pderiv_sphereQuadratic, map_one, sub_zero, pderiv_X, Pi.single_apply,
    eval_X, map_ofNat, Nat.reduceSub, pow_one, htwo, zero_mul, zero_add,
    Derivation.map_one_eq_zero]
  simp only [sphereQuadratic, map_sum, map_pow, eval_X]
  split_ifs <;> simp [htwo] <;> ring

theorem eval_pderiv_spherePenalty_radial (G : Form n (2 * d)) (ρ : ℝ)
    {u : Fin n → ℝ} (hu : u ∈ sphereSet n) (i j : Fin n) :
    eval (fun k ↦ ρ * u k) (pderiv j (pderiv i (spherePenalty G))) =
      ρ ^ (2 * d - 2) *
        (G.ambientHessian u i j - spherePolyMin G.toMvPolynomial *
          (4 * (d : ℝ) * (d - 1 : ℕ) * u i * u j +
            2 * (d : ℝ) * (if i = j then 1 else 0))) +
      2 * (d : ℝ) * (8 * ρ ^ 2 * u i * u j +
        4 * (ρ ^ 2 - 1) * (if i = j then 1 else 0)) := by
  have huq : ∑ k, u k ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu
  have hhom : (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) *
      sphereQuadratic n ^ d).IsHomogeneous (2 * d) :=
    G.toMvPolynomial_isHomogeneous.sub
      (((sphereQuadratic_isHomogeneous n).pow d).C_mul _)
  rw [spherePenalty, map_add, map_add, map_add,
    homogeneous_hessian_const_mul hhom]
  simp only [map_sub, pderiv_C_mul]
  simp only [map_mul, eval_C, eval_pderiv_sqRadius_pow hu, eval_pderiv_radialPenalty,
    mul_pow, ← Finset.mul_sum, huq, mul_one, Form.ambientHessian]
  ring

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
