import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.GreatCirclePolynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv

/-! Quadratic Taylor approximation on the shrinking real great-circle arc. -/

noncomputable section

open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem iteratedDeriv_real_slice {f : ℂ → E} (hf : Differentiable ℂ f) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ f t) = fun t : ℝ ↦ iteratedDeriv j f (t : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    have hj : Differentiable ℂ (iteratedDeriv j f) := hf.contDiff.differentiable_iteratedDeriv' j
    have hc := (hj (t:ℂ)).hasDerivAt.scomp t Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def] using hc.deriv

/-- At angular distance at most `r`, the absolute error of the quadratic
Taylor vector is bounded by a constant times `k*r³`. -/
theorem circleVector_taylor_error {n m k : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ)
    (hp : ∀ j, (p j).totalDegree ≤ k) (a b : Fin n → ℂ) (hk : 2 ≤ k)
    {r A : ℝ} (hr : 0 < r) (hkr : (k:ℝ)*r ≤ 1) (hA : 0 ≤ A)
    (hb : ∀ t : ℝ, ‖circleVector p a b t‖ ≤ A*(r^2 + Real.sin t^2))
    {t : ℝ} (ht : t ∈ Icc 0 r) :
    let f := circleVector p a b
    ‖f t - (f 0 + t • deriv f 0 + (t^2/2) • iteratedDeriv 2 f 0)‖ ≤
      (375 * Real.exp 2)*A*k*t^3 := by
  intro f
  have hd : Differentiable ℂ f :=
    differentiable_euclidean.mpr fun j ↦ circleRestriction_differentiable (p j) a b
  let g (t : ℝ) := f (t:ℂ)
  have hg (j : ℕ) : ContDiff ℝ j g :=
    ((hd.contDiff : ContDiff ℂ j f).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hi {j : ℕ} {u : ℝ} (hu : u ∈ Icc 0 r) :
      iteratedDerivWithin j g (Icc 0 r) u = iteratedDeriv j f (u:ℂ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr) (hg j).contDiffAt hu]
    exact congrFun (iteratedDeriv_real_slice hd j) u
  have hrem := taylor_mean_remainder_bound (n := 2) hr.le (hg 3).contDiffOn ht
    (C := (750 * Real.exp 2)*A*k) (fun u hu ↦ by
      rw [hi hu]
      exact circleVector_localized_third_derivative p hp a b hk hr hkr hA hb
        (by simpa [abs_of_nonneg hu.1] using hu.2))
  have hzero : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hpoly : taylorWithinEval g 2 (Icc 0 r) 0 t =
      f 0 + t • deriv f 0 + (t^2/2) • iteratedDeriv 2 f 0 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hi hzero, hi hzero]
    norm_num [g, div_eq_inv_mul]
  rw [hpoly] at hrem
  exact hrem.trans_eq (by norm_num; ring)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
