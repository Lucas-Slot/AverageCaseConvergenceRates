import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.OneDimensionalTaylor

/-!
# Second-order Fermat rule

A twice continuously differentiable real function has nonnegative second derivative
at a local minimum.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A twice continuously differentiable real function has nonnegative second derivative at
a local minimum. -/
theorem iteratedDeriv_two_nonneg_of_isLocalMin {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hmin : IsLocalMin f 0) :
    0 ≤ iteratedDeriv 2 f 0 := by
  by_contra hnonneg
  have hneg : iteratedDeriv 2 f 0 < 0 := lt_of_not_ge hnonneg
  have hsecondNeg : ∀ᶠ y in 𝓝 0, iteratedDeriv 2 f y < 0 :=
    (hf.continuous_iteratedDeriv' 2).continuousAt.eventually_lt
      continuousAt_const hneg
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp (hmin.and hsecondNeg)
  let c : ℝ := eps / 2
  have hcpos : 0 < c := by dsimp [c]; linarith
  have hcball : c ∈ Metric.ball (0 : ℝ) eps := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [c]
    rw [sub_zero, abs_of_pos (by linarith)]
    linarith
  have hminc : f 0 ≤ f c := (hball hcball).1
  obtain ⟨xi, hxi, htaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x := c) (x₀ := 0) (n := 1) hcpos.ne hf.contDiffOn
  have hxibounds : 0 < xi ∧ xi < c := by
    simpa [uIoo, min_eq_left hcpos.le, max_eq_right hcpos.le] using hxi
  have hxiball : xi ∈ Metric.ball (0 : ℝ) eps := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxibounds.1]
    have hc_lt_eps : c < eps := by
      dsimp [c]
      linarith
    linarith
  have hxineg : iteratedDeriv 2 f xi < 0 := (hball hxiball).2
  have htaylorPoly : taylorWithinEval f 1 (uIcc 0 c) 0 c = f 0 := by
    rw [show 1 = 0 + 1 by omega, taylorWithinEval_succ, taylor_within_zero_eval]
    have hwithin : iteratedDerivWithin 1 f (uIcc 0 c) 0 = iteratedDeriv 1 f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hcpos.ne)
        (hf.contDiffAt.of_le (by norm_num)) (by simp [uIcc, hcpos.le])
    rw [hwithin, iteratedDeriv_one, hmin.deriv_eq_zero]
    norm_num
  rw [htaylorPoly] at htaylor
  norm_num at htaylor
  have hsquare : 0 < c ^ 2 := sq_pos_of_pos hcpos
  have hprod : iteratedDeriv 2 f xi * c ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hxineg hsquare
  have : f c - f 0 < 0 := by nlinarith
  linarith

end UpperBounds
end AverageCase
end OptimalConvergenceRates
