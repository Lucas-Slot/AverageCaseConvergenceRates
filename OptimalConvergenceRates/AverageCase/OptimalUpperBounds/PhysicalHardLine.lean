import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardMetricComparison
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHardCurvature
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredSlopeValues

/-! The physical hard Hessian on a fixed sampled Taylor fiber can be
read from the real objective on hard lines. Its value is independent
of both soft slopes. -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_hard_values {n d : ℕ} (hd : 1 ≤ 2*d) (p : Fin n → ℝ) (U : ChartFrame n)
    (j : Fin 2 ↪ Fin n) (F G : Form (n+1) (2*d)) (w : Fin n → ℝ) (hw : ∀ i, w (j i) = 0) :
    let S (H : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl p U H)
    (S G).2 = (S F).2 → affineProjectiveValue G (p+U w) = affineProjectiveValue F (p+U w) := by
  intro S hs
  have H := exactTiltObjective_variation hd F p U j (fun i ↦ (S G).1 i-(S F).1 i) w
  rw [← frozen_slopes_variation hd p U j G F hs] at H
  simpa only [exactTiltCoordinate_physical,hw,zero_mul,mul_zero,Finset.sum_const_zero,add_zero] using H

theorem physical_hard_line_second {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × (Fin k → ℂ) → ℂ} (ha : AnalyticAt ℂ f 0) (v : Fin k → ℝ) :
    deriv (deriv (fun t : ℝ ↦ (f (0,realSlice (t • v))).re)) 0 =
      (fiberHessian f 0 (realSlice v) (realSlice v)).re := by
  let w : E × (Fin k → ℂ) := (0,realSlice v)
  let g (t : ℂ) := f (t • w)
  have hg : AnalyticAt ℂ g 0 := by
    have H : AnalyticAt ℂ f ((0 : ℂ) • w) := by simpa using ha
    exact H.comp (f := fun z : ℂ ↦ z • w) (analyticAt_id.smul analyticAt_const)
  obtain ⟨p,hp⟩ := ha
  have H := directional_complex_second hp w
  obtain ⟨_,hpf⟩ := hp
  have hdiag := hpf.factorial_smul w 2
  have hh : deriv (deriv g) 0 = fiberHessian f 0 (realSlice v) (realSlice v) := by
    change _ = (fderiv ℂ (fderiv ℂ f) 0) w w
    rw [show deriv (deriv g) 0 = _ from H]
    simpa [Nat.factorial_succ,two_nsmul,two_mul,iteratedFDeriv_two_apply] using hdiag
  have he (t : ℝ) : (t : ℂ) • w = (0,realSlice (t • v)) := by
    apply Prod.ext
    · simp [w]
    · ext i; simp [w,realSlice,smul_eq_mul]
  have hid : (fun t : ℝ ↦ (f (0,realSlice (t • v))).re) = fun t : ℝ ↦ (g (t : ℂ)).re :=
    funext fun t ↦ congrArg (fun z ↦ (f z).re) (he t).symm
  have hr := scaled_real_second (g := g) (t := 0) (S := 1) zero_lt_one (by simpa using hg)
  rw [hid,← hh]
  simpa using hr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
