import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UniformStationarity
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallValueGradient

/-! The quantitative curvature branch of normalized analytic stopping, including
the real slice and the uniform physical domains for the split. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem normalized_stationary_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) :
    ∃ ε R ρ : ℝ, 0 < ε ∧ 0 < R ∧ 0 < ρ ∧ ρ ≤ R ∧ R ≤ 1/4 ∧
      ∀ (f : E × ℂ → ℂ) (S : Set E), (0:E) ∈ S → AnalyticOnNhd ℂ f (ball 0 1) →
      (∀ z ∈ ball 0 1, ‖f z‖ ≤ M) →
      (∀ x ∈ S, ‖x‖ < 1 → NonnegativeDiameter (fun z ↦ f (x,z)) 1) →
      (f 0).re ≤ ε → ∀ a : ℝ, m ≤ a → verticalDerivative (verticalDerivative f) 0 = (a:ℂ) →
      ∃ (g b : E → ℂ) (u : E × ℂ → ℂ), ∀ x ∈ ball 0 ρ,
        ‖g x‖ ≤ 3*R/16 ∧ deriv (fun z ↦ f (x,z)) (g x) = 0 ∧ AnalyticAt ℂ g x ∧
        (x ∈ S → (g x).im = 0) ∧ ‖deriv (deriv (fun z ↦ f (x,z))) (g x) - (a:ℂ)‖ ≤ a/4 ∧
        b x = f (x,g x) ∧ AnalyticAt ℂ b x ∧ ‖b x‖ ≤ M ∧ (x ∈ S → 0 ≤ b x) ∧
        ∀ z ∈ ball 0 (R/4), AnalyticAt ℂ u (x,z) ∧ f (x,z) = b x + u (x,z)^2 ∧
          ‖u (x,z)‖^2 ≤ 2*M ∧ (x ∈ S → z.im = 0 → (u (x,z)).im = 0) := by
  let R := min (1/4:ℝ) (m/(2048*(M+1)))
  let ρ := min R (m*R/(2048*(M+1)))
  let t := min (1/4:ℝ) (m*R/(1024*(M+1)))
  let ε := m*R*t/64
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hR₁ : R ≤ 1/4 := min_le_left ..
  have hρR : ρ ≤ R := min_le_left ..
  have hRM := (le_div_iff₀ (by positivity : 0<2048*(M+1))).mp (min_le_right .. : R ≤ m/(2048*(M+1)))
  have hρM := (le_div_iff₀ (by positivity : 0<2048*(M+1))).mp (min_le_right .. : ρ ≤ m*R/(2048*(M+1)))
  have htM := (le_div_iff₀ (by positivity : 0<1024*(M+1))).mp (min_le_right .. : t ≤ m*R/(1024*(M+1)))
  refine ⟨ε,R,ρ,hε,hR,hρ,hρR,hR₁,?_⟩
  intro f S hS hf hb hn hval a ha hess
  have hmR := mul_le_mul_of_nonneg_right ha hR.le
  have hpair {x : E} {z : ℂ} (hx : x ∈ ball 0 ρ) (hz : z ∈ ball 0 R) : (x,z) ∈ ball 0 1 := by
    exact mem_ball_zero_iff.mpr (max_lt (by linarith [mem_ball_zero_iff.mp hx] : ‖x‖ < 1)
      (by linarith [mem_ball_zero_iff.mp hz] : ‖z‖ < 1))
  have hline {z : ℂ} (hz : z ∈ ball 0 1) : ((0:E),z) ∈ ball 0 1 := by
    simpa [mem_ball_zero_iff,Prod.norm_def] using hz
  have hh := small_value_gradient ht (min_le_left .. : t ≤ 1/4)
    (f := fun z ↦ f (0,z)) (fun z hz ↦ (hf _ (hline hz)).comp
      (f := fun z : ℂ ↦ ((0:E),z)) (analyticAt_const.prod analyticAt_id))
    (hn 0 hS (by simp)) (fun z hz ↦ hb _ (hline hz))
  have hstart : ‖verticalDerivative f 0‖ ≤ a*R/32 := by
    rw [← show deriv (fun z : ℂ ↦ f (0,z)) 0 = verticalDerivative f 0 from
      chart_fiber_deriv (hf _ (hline (mem_ball_self zero_lt_one))).differentiableAt]
    have hε' : (f 0).re/t ≤ m*R/64 := (div_le_iff₀ ht).mpr (by dsimp [ε] at hval; linarith)
    change ‖deriv (fun z : ℂ ↦ f (0,z)) 0‖ ≤ (f 0).re/t + 8*M*t at hh
    have hrate : 8*M*t ≤ m*R/64 := by nlinarith only [htM,ht.le,mul_nonneg ht.le hM]
    linarith only [hh,hε',hrate,hmR]
  obtain ⟨htest₁,htest₂⟩ := uniform_stationary_tests hf hb hR hρ hρR hR₁ hstart hess
    (by nlinarith only [hρM,hρ.le,hmR]) (by nlinarith only [hRM,hR.le,ha])
  apply analytic_split isOpen_ball hR (hm.trans_le ha)
    (fun x hx z hz ↦ hf _ (hpair hx hz)) (fun x hx z hz ↦ hb _ (hpair hx hz)) _
    htest₁ htest₂
  intro x hx t ht'
  apply hn x hx.2 (by linarith [mem_ball_zero_iff.mp hx.1])
  exact ball_subset_ball (by linarith) ht'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
