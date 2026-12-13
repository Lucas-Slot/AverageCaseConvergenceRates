import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessian
import OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilteredRootHessianCommutation

/-!
# Sphere minimizers and good-scale Hessian geometry

This module gives the set-theoretic foundation for the quadratic-patch construction.  It
packages the zero set of a polynomial centered at its sphere minimum and rewrites the
complement of the small-Hessian event as a uniform strict-stretch statement at every
spherical critical point.
-/

open MvPolynomial Set Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Ambient representatives of the points at which `p` attains its minimum on the sphere. -/
def sphereMinimizerSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ sphereSet n ∧ MvPolynomial.eval x p = spherePolyMin p}

@[simp]
theorem mem_sphereMinimizerSet {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ sphereMinimizerSet p ↔
      x ∈ sphereSet n ∧ MvPolynomial.eval x p = spherePolyMin p :=
  Iff.rfl

theorem sphereMinimizerSet_nonempty {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) ℝ) : (sphereMinimizerSet p).Nonempty := by
  obtain ⟨x, hx, hxmin⟩ := spherePolyMin_mem hn p
  exact ⟨x, hx, hxmin⟩

theorem sphereMinimizerSet_isClosed {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsClosed (sphereMinimizerSet p) := by
  exact sphereSet_isClosed.inter
    (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const)

theorem sphereMinimizerSet_isCompact {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsCompact (sphereMinimizerSet p) := by
  exact sphereSet_compact.of_isClosed_subset
    (sphereMinimizerSet_isClosed p) fun _ hx ↦ hx.1

/-- The centered polynomial vanishes precisely at its sphere minimizers. -/
theorem centered_eval_eq_zero_iff_mem_sphereMinimizerSet {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ∈ sphereSet n) :
    MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) = 0 ↔
      x ∈ sphereMinimizerSet p := by
  simp only [map_sub, eval_C, mem_sphereMinimizerSet, hx, true_and, sub_eq_zero]

/-- Away from the minimizer set, the centered polynomial is strictly positive on the sphere. -/
theorem centered_eval_pos_of_not_mem_sphereMinimizerSet {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ∈ sphereSet n)
    (hxmin : x ∉ sphereMinimizerSet p) :
    0 < MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) := by
  have hnonneg := centerAtSphereMin_nonnegative p x hx
  have hne : MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) ≠ 0 :=
    fun hzero ↦ hxmin ((centered_eval_eq_zero_iff_mem_sphereMinimizerSet p hx).mp hzero)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Every coordinate-rotation derivative of a polynomial vanishes at a sphere minimizer. -/
theorem eval_rotationDeriv_eq_zero_of_mem_sphereMinimizerSet {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ sphereMinimizerSet p) (i j : Fin n) :
    MvPolynomial.eval x (rotationDeriv i j p) = 0 := by
  by_cases hij : i = j
  · subst j
    simp [rotationDeriv]
  · let xs : sphereSet n := ⟨x, hx.1⟩
    let f : ℝ → ℝ := fun s ↦
      MvPolynomial.eval (coordinateRotationFlow i j hij s xs).1 p
    have hlocal : IsLocalMin f 0 := by
      apply Filter.Eventually.of_forall
      intro s
      change MvPolynomial.eval (coordinateRotationFlow i j hij 0 xs).1 p ≤
        MvPolynomial.eval (coordinateRotationFlow i j hij s xs).1 p
      rw [coordinateRotationFlow_zero]
      change MvPolynomial.eval x p ≤
        MvPolynomial.eval (coordinateRotationFlow i j hij s xs).1 p
      rw [hx.2]
      exact spherePolyMin_le_eval p _ (coordinateRotationFlow i j hij s xs).2
    have hderiv := hasDerivAt_eval_coordinateRotationFlow p i j hij xs
    exact hlocal.hasDerivAt_eq_zero hderiv

/-- Every minimizer of a form on the algebraic sphere is a spherical critical point.  The
proof uses only the repository's explicit coordinate-rotation flows and Fermat's rule. -/
theorem sphereGradient_eq_zero_of_mem_sphereMinimizerSet {n D : ℕ}
    (G : Form n D) {x : Fin n → ℝ}
    (hx : x ∈ sphereMinimizerSet G.toMvPolynomial) :
    G.sphereGradient x = 0 := by
  have hxsum : ∑ j, x j ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hx.1
  have hcross (i j : Fin n) :
      x i * G.ambientGradient x j - x j * G.ambientGradient x i = 0 := by
    rw [show x i * G.ambientGradient x j - x j * G.ambientGradient x i =
      MvPolynomial.eval x (rotationDeriv i j G.toMvPolynomial) by
        exact (QuarticConvergence.eval_rotationDeriv_eq G.toMvPolynomial x i j).symm]
    exact eval_rotationDeriv_eq_zero_of_mem_sphereMinimizerSet G.toMvPolynomial hx i j
  funext i
  simp only [Form.sphereGradient, tangentProject, Pi.zero_apply]
  change G.ambientGradient x i -
    (∑ j, x j * G.ambientGradient x j) * x i = 0
  calc
    G.ambientGradient x i - (∑ j, x j * G.ambientGradient x j) * x i =
        (∑ j, x j ^ 2) * G.ambientGradient x i -
          (∑ j, x j * G.ambientGradient x j) * x i := by rw [hxsum, one_mul]
    _ = ∑ j, x j *
          (x j * G.ambientGradient x i - x i * G.ambientGradient x j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _hj
      rw [hcross j i, mul_zero]

/-- Uniform strict stretch of the tangent Hessian at all spherical critical points. -/
def HasCriticalHessianStrictStretch {n D : ℕ} (G : Form n D) (t : ℝ) : Prop :=
  ∀ x v : Fin n → ℝ,
    euclideanNorm x = 1 → euclideanNorm v = 1 → dot x v = 0 →
      G.sphereGradient x = 0 → t < euclideanNorm (G.tangentHessianApply x v)

/-- Negating the existential small-Hessian event exposes the pointwise strict-stretch
statement needed by the deterministic patch construction. -/
theorem not_smallCriticalHessian_iff_strictStretch {n D : ℕ}
    (G : Form n D) (t : ℝ) :
    ¬ SmallCriticalHessian G t ↔ HasCriticalHessianStrictStretch G t := by
  constructor
  · intro hsmall x v hx hv horth hcritical
    exact lt_of_not_ge fun hle ↦ hsmall ⟨x, v, hx, hv, horth, hcritical, hle⟩
  · intro hstretch hsmall
    obtain ⟨x, v, hx, hv, horth, hcritical, hle⟩ := hsmall
    exact (not_le_of_gt (hstretch x v hx hv horth hcritical)) hle

theorem GoodAtScale.hasCriticalHessianStrictStretch {n D : ℕ}
    {G : Form n D} {t : ℝ} (h : GoodAtScale G t) :
    HasCriticalHessianStrictStretch G t :=
  (not_smallCriticalHessian_iff_strictStretch G t).mp h.2

/-- A positive good scale makes the tangent Hessian injective on unit tangent directions at
every spherical critical point. -/
theorem GoodAtScale.tangentHessianApply_ne_zero {n D : ℕ}
    {G : Form n D} {t : ℝ} (h : GoodAtScale G t) (ht : 0 < t)
    {x v : Fin n → ℝ} (hx : euclideanNorm x = 1) (hv : euclideanNorm v = 1)
    (horth : dot x v = 0) (hcritical : G.sphereGradient x = 0) :
    G.tangentHessianApply x v ≠ 0 := by
  intro hzero
  have hpositive : 0 < euclideanNorm (G.tangentHessianApply x v) :=
    ht.trans (h.hasCriticalHessianStrictStretch x v hx hv horth hcritical)
  simp [hzero, euclideanNorm] at hpositive

/-- The good condition is monotone when the requested Hessian scale is decreased. -/
theorem GoodAtScale.mono {n D : ℕ} {G : Form n D} {s t : ℝ}
    (h : GoodAtScale G t) (hst : s ≤ t) : GoodAtScale G s := by
  refine ⟨h.1, ?_⟩
  rw [not_smallCriticalHessian_iff_strictStretch]
  intro x v hx hv horth hcritical
  exact hst.trans_lt (h.hasCriticalHessianStrictStretch x v hx hv horth hcritical)

/-- On a good form, every sphere minimizer has tangent-Hessian stretch strictly larger
than the requested scale in every unit tangent direction. -/
theorem GoodAtScale.minimizer_tangentHessian_strictStretch {n D : ℕ}
    {G : Form n D} {t : ℝ} (h : GoodAtScale G t)
    {x v : Fin n → ℝ} (hx : x ∈ sphereMinimizerSet G.toMvPolynomial)
    (hv : euclideanNorm v = 1) (horth : dot x v = 0) :
    t < euclideanNorm (G.tangentHessianApply x v) := by
  have hxsum : ∑ i, x i ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hx.1
  have hxnorm : euclideanNorm x = 1 := by
    rw [euclideanNorm, hxsum, Real.sqrt_one]
  exact h.hasCriticalHessianStrictStretch x v hxnorm hv horth
    (sphereGradient_eq_zero_of_mem_sphereMinimizerSet G hx)

/-- Any open neighborhood of all sphere minimizers has a strictly positive centered-polynomial
level on its nonempty compact complement.  The later patch construction strengthens this
qualitative gap to the explicit order `t ^ 3` estimate. -/
theorem exists_centered_eval_pos_lowerBound_on_compl {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hminimizers : sphereMinimizerSet p ⊆ U)
    (hcompl : (sphereSet n \ U).Nonempty) :
    ∃ beta : ℝ, 0 < beta ∧ ∀ x ∈ sphereSet n, x ∉ U →
      beta ≤ MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) := by
  have hcompact : IsCompact (sphereSet n \ U) :=
    sphereSet_compact.of_isClosed_subset
      (sphereSet_isClosed.inter hU.isClosed_compl) (by
        intro x hx
        exact hx.1)
  obtain ⟨x0, hx0, hx0min⟩ := hcompact.exists_isMinOn hcompl
    (MvPolynomial.continuous_eval
      (p - MvPolynomial.C (spherePolyMin p))).continuousOn
  have hx0not : x0 ∉ sphereMinimizerSet p := fun hxmin ↦ hx0.2 (hminimizers hxmin)
  have hpositive := centered_eval_pos_of_not_mem_sphereMinimizerSet p hx0.1 hx0not
  refine ⟨MvPolynomial.eval x0 (p - MvPolynomial.C (spherePolyMin p)),
    hpositive, ?_⟩
  intro x hx hxU
  exact hx0min ⟨hx, hxU⟩

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
