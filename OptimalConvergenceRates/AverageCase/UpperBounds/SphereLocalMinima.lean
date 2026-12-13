import OptimalConvergenceRates.AverageCase.UpperBounds.ChartMinimizerFiniteness

/-!
# Spherical local minima

The deterministic patch construction is indexed by all local minima, not only by global
minimizers. This module defines the constrained local-minimum set and proves that every one
of its points is a spherical critical point.
-/

open MvPolynomial Set Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Ambient representatives of constrained local minima of a polynomial on the sphere. -/
def sphereLocalMinimizerSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {x | x ∈ sphereSet n ∧
    IsLocalMinOn (fun y ↦ MvPolynomial.eval y p) (sphereSet n) x}

@[simp] theorem mem_sphereLocalMinimizerSet {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ} :
    x ∈ sphereLocalMinimizerSet p ↔
      x ∈ sphereSet n ∧
        IsLocalMinOn (fun y ↦ MvPolynomial.eval y p) (sphereSet n) x :=
  Iff.rfl

theorem sphereMinimizerSet_subset_sphereLocalMinimizerSet {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    sphereMinimizerSet p ⊆ sphereLocalMinimizerSet p := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  change MvPolynomial.eval x p ≤ MvPolynomial.eval y p
  rw [hx.2]
  exact spherePolyMin_le_eval p y hy

theorem eval_rotationDeriv_eq_zero_of_mem_sphereLocalMinimizerSet {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ sphereLocalMinimizerSet p) (i j : Fin n) :
    MvPolynomial.eval x (rotationDeriv i j p) = 0 := by
  by_cases hij : i = j
  · subst j
    simp [rotationDeriv]
  · let xs : sphereSet n := ⟨x, hx.1⟩
    let γ : ℝ → (Fin n → ℝ) :=
      fun s ↦ (coordinateRotationFlow i j hij s xs).1
    let f : ℝ → ℝ := fun s ↦ MvPolynomial.eval (γ s) p
    have hγderiv := hasDerivAt_coordinateRotationFlow_zero i j hij xs
    have hγwithin : Tendsto γ (𝓝 0) (𝓝[sphereSet n] (γ 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hγderiv.continuousAt, Filter.Eventually.of_forall ?_⟩
      intro s
      exact (coordinateRotationFlow i j hij s xs).2
    have hxzero : IsLocalMinOn (fun y ↦ MvPolynomial.eval y p)
        (sphereSet n) (γ 0) := by
      simpa [γ, xs] using hx.2
    have hlocal : IsLocalMin f 0 := by
      have hcomp := hxzero.comp_of_tendsto hγwithin
      simpa [IsLocalMin, f, Function.comp_def] using hcomp
    have hderiv := hasDerivAt_eval_coordinateRotationFlow p i j hij xs
    exact hlocal.hasDerivAt_eq_zero hderiv

/-- Every constrained local minimum of a form is a spherical critical point. -/
theorem sphereGradient_eq_zero_of_mem_sphereLocalMinimizerSet {n D : ℕ}
    (G : Form n D) {x : Fin n → ℝ}
    (hx : x ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    G.sphereGradient x = 0 := by
  have hxsum : ∑ j, x j ^ 2 = 1 := by
    simpa only [sphereSet, sphereQuadratic, map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hx.1
  have hcross (i j : Fin n) :
      x i * G.ambientGradient x j - x j * G.ambientGradient x i = 0 := by
    rw [show x i * G.ambientGradient x j - x j * G.ambientGradient x i =
      MvPolynomial.eval x (rotationDeriv i j G.toMvPolynomial) by
        exact (QuarticConvergence.eval_rotationDeriv_eq G.toMvPolynomial x i j).symm]
    exact eval_rotationDeriv_eq_zero_of_mem_sphereLocalMinimizerSet
      G.toMvPolynomial hx i j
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

end OptimalConvergenceRates.AverageCase.UpperBounds
