import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BlaschkeDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Reflection across the real diameter and real zeros of nonnegative holomorphic functions. -/

noncomputable section

open Set Metric Filter Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def diskReflect (f : ℂ → ℂ) (z : ℂ) : ℂ := conj (f (conj z))

theorem diskReflect_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (diskReflect f) z := by
  let U := {w : ℂ | AnalyticAt ℂ f (conj w)}
  have hU : IsOpen U := (isOpen_analyticAt ℂ f).preimage continuous_conj
  have hd : DifferentiableOn ℂ (diskReflect f) U := by
    intro w hw
    have H := (show AnalyticAt ℂ f (conj w) from hw).differentiableAt.hasDerivAt.conj_conj
    rw [conj_conj] at H
    exact H.differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd hU z hf

theorem diskReflect_analytic {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R)) :
    AnalyticOnNhd ℂ (diskReflect f) (ball 0 R) :=
  fun z hz ↦ diskReflect_analyticAt (hf _ (by simpa [mem_ball_zero_iff] using hz))

def NonnegativeDiameter (f : ℂ → ℂ) (R : ℝ) : Prop :=
  ∀ x : ℝ, (x : ℂ) ∈ ball 0 R → 0 ≤ f x

theorem diskReflect_eq {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : NonnegativeDiameter f R) :
    EqOn (diskReflect f) f (ball 0 R) := by
  apply (diskReflect_analytic hf).eqOn_of_preconnected_of_mem_closure hf
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min ε R / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htR : t < R := by dsimp [t]; linarith [min_le_right ε R]
  have hte : t < ε := by dsimp [t]; linarith [min_le_left ε R]
  have hn' : 0 ≤ f (t : ℂ) := hn t (by simpa [mem_ball_zero_iff, Real.norm_of_nonneg ht.le] using htR)
  refine ⟨(t : ℂ), ⟨?_, ?_⟩, ?_⟩
  · have hi := (Complex.nonneg_iff.mp hn').2
    change conj (f (conj (t : ℂ))) = f (t : ℂ)
    rw [conj_ofReal]
    apply Complex.ext <;> simp [← hi]
  · simpa using ht.ne'
  · simpa [dist_comm, Real.norm_of_nonneg ht.le] using hte

/-- A zero on a real interval of nonnegativity has zero complex derivative. -/
theorem deriv_zero_of_nonneg_real_neighborhood {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hn : ∀ᶠ t : ℝ in 𝓝 x, 0 ≤ f t) (hz : f x = 0) :
    deriv f (x : ℂ) = 0 := by
  let g (t : ℝ) := (f t).re
  let u (t : ℝ) := (f t * I).re
  have hg : IsLocalMin g x := by
    filter_upwards [hn] with t ht
    simpa [g, hz] using (Complex.nonneg_iff.mp ht).1
  have hu : IsLocalMin u x := by
    filter_upwards [hn] with t ht
    have H := (Complex.nonneg_iff.mp ht).2
    simp [u, hz, mul_re, ← H]
  have hd := hf.differentiableAt.hasDerivAt
  have hre := hd.real_of_complex.deriv.symm.trans hg.deriv_eq_zero
  have him := (hd.mul_const I).real_of_complex.deriv.symm.trans hu.deriv_eq_zero
  apply Complex.ext
  · exact hre
  · simpa [mul_re] using him

/-- At a zero on the open real diameter, real nonnegativity forces the full complex
derivative to vanish. -/
theorem deriv_zero_on_diameter {f : ℂ → ℂ} {R x : ℝ} (hx : (x : ℂ) ∈ ball 0 R)
    (hf : AnalyticAt ℂ f (x : ℂ)) (hn : NonnegativeDiameter f R) (hz : f x = 0) :
    deriv f (x : ℂ) = 0 := by
  apply deriv_zero_of_nonneg_real_neighborhood hf _ hz
  filter_upwards [(Complex.continuous_ofReal.tendsto x) (isOpen_ball.mem_nhds hx)] with t ht
  exact hn t ht

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
