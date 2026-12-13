import OptimalConvergenceRates.AverageCase.UpperBounds.ConditionedAssembly
import OptimalConvergenceRates.AverageCase.UpperBounds.FactorVectorApproximation

/-!
# From filtered factor vectors to the conditioned approximation

This module states the remaining quadratic-patch/filter input in terms of actual finite factor
vectors and ambient polynomials.  Dimension-free scalarization then proves the ordinary-SOS
power-24 approximation required by `ConditionedAssembly`.
-/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- If both a factor vector and its polynomial approximation are uniformly bounded, their
Euclidean difference controls the difference of their squared norms. -/
theorem sphereSupNorm_sub_sumSquaresPolynomial_le_of_two_norm_bounds
    {n N : ℕ} (hn : 0 < n) (F : MvPolynomial (Fin n) ℝ)
    (g : Fin N → (Fin n → ℝ) → ℝ) (q : Fin N → MvPolynomial (Fin n) ℝ)
    {Mg Mq delta : ℝ} (hdelta : 0 ≤ delta)
    (hfactor : ∀ x, x ∈ sphereSet n → MvPolynomial.eval x F = ∑ j, (g j x) ^ 2)
    (hgnorm : ∀ x, x ∈ sphereSet n → ‖WithLp.toLp 2 (fun j ↦ g j x)‖ ≤ Mg)
    (hqnorm : ∀ x, x ∈ sphereSet n →
      ‖WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (q j))‖ ≤ Mq)
    (herror : ∀ x, x ∈ sphereSet n →
      ‖WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j))‖ ≤ delta) :
    sphereSupNorm (F - sumSquaresPolynomial q) ≤ delta * (Mg + Mq) := by
  apply sphereSupNorm_le_of_bound hn
  intro x hx
  let gv : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ g j x
  let qv : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun j ↦ MvPolynomial.eval x (q j)
  have hdiff_eq : gv - qv =
      WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j)) := by
    ext j
    rfl
  have hdiff : ‖gv - qv‖ ≤ delta := by
    rw [hdiff_eq]
    exact herror x hx
  have hsum : ‖gv‖ + ‖qv‖ ≤ Mg + Mq :=
    add_le_add (hgnorm x hx) (hqnorm x hx)
  have hgvSq : ‖gv‖ ^ 2 = ∑ j, (g j x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  calc
    |MvPolynomial.eval x (F - sumSquaresPolynomial q)| =
        |‖gv‖ ^ 2 - ‖qv‖ ^ 2| := by
      rw [map_sub, eval_sumSquaresPolynomial, hfactor x hx, ← hgvSq]
    _ ≤ ‖gv - qv‖ * (‖gv‖ + ‖qv‖) := abs_sq_norm_sub_sq_norm_le gv qv
    _ ≤ delta * (Mg + Mq) := mul_le_mul hdiff hsum (by positivity) hdelta

/-- Remaining deterministic analytic input in concrete factor form.  It supplies bounded
factor functions, bounded polynomial Boolean approximants, a `t⁻³⁶ k⁻²⁴` vector error,
and degree linear in `k`. -/
def HasConditionedFactorApproximationExponentFive (n D : ℕ) : Prop :=
  ∃ A t₀ M : ℝ, ∃ b k₀ : ℕ,
    0 < A ∧ 0 < t₀ ∧ 0 < M ∧ 1 ≤ b ∧ 0 < k₀ ∧
    ∀ (G : Form n D) (t : ℝ) (k : ℕ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ → k₀ ≤ k →
      ∃ (N : ℕ) (g : Fin N → (Fin n → ℝ) → ℝ)
        (q : Fin N → MvPolynomial (Fin n) ℝ),
        (∀ x, x ∈ sphereSet n →
          MvPolynomial.eval x
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ x, x ∈ sphereSet n → ‖WithLp.toLp 2 (fun j ↦ g j x)‖ ≤ M) ∧
        (∀ x, x ∈ sphereSet n →
          ‖WithLp.toLp 2 (fun j ↦ MvPolynomial.eval x (q j))‖ ≤ M) ∧
        (∀ x, x ∈ sphereSet n →
          ‖WithLp.toLp 2 (fun j ↦ g j x - MvPolynomial.eval x (q j))‖ ≤
            A / (t ^ 36 * (k : ℝ) ^ 24)) ∧
        ∀ j, (q j).totalDegree ≤ b * k

/-- Concrete bounded filtered factors provide the power-24 ordinary-SOS approximation. -/
theorem hasConditionedSOSApproximationExponentFive_of_factors
    {n D : ℕ} (hn : 3 ≤ n) (h : HasConditionedFactorApproximationExponentFive n D) :
    HasConditionedSOSApproximationExponentFive n D := by
  obtain ⟨A, t₀, M, b, k₀, hA, ht₀, hM, hb, hk₀, hfactors⟩ := h
  refine ⟨2 * A * M, t₀, b, k₀, by positivity, ht₀, hb, hk₀, ?_⟩
  intro G t hunit hgood ht htupper k hk
  obtain ⟨N, g, q, hfactor, hgnorm, hqnorm, herror, hdegree⟩ :=
    hfactors G t k hunit hgood ht htupper hk
  refine ⟨sumSquaresPolynomial q, ⟨degreeBoundedSOS_sumSquaresPolynomial q hdegree⟩, ?_⟩
  have hkpos : 0 < k := hk₀.trans_le hk
  have hdelta : 0 ≤ A / (t ^ 36 * (k : ℝ) ^ 24) := by positivity
  have hbound := sphereSupNorm_sub_sumSquaresPolynomial_le_of_two_norm_bounds
    (by omega : 0 < n)
    (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial))
    g q hdelta hfactor hgnorm hqnorm herror
  calc
    sphereSupNorm
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial) -
          sumSquaresPolynomial q) ≤
        (A / (t ^ 36 * (k : ℝ) ^ 24)) * (M + M) := hbound
    _ = (2 * A * M / t ^ 36) / (k : ℝ) ^ 24 := by
      field_simp
      ring

/-- Concrete bounded filtered factors therefore provide the final conditioned certificate. -/
theorem hasConditionedCertificateExponentFive_of_factors
    {n D : ℕ} (hn : 3 ≤ n) (h : HasConditionedFactorApproximationExponentFive n D) :
    HasConditionedCertificateExponentFive n D :=
  hasConditionedCertificateExponentFive_of_sosApproximation hn
    (hasConditionedSOSApproximationExponentFive_of_factors hn h)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
