import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingFamily
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedSplitChart

/-! One uniform step of stationary reduction. All radii are chosen before the
objective, its parent scale and the requested physical resolution. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realParameterSet (n : ℕ) : Set (Fin n → ℂ) := range (fun x : Fin n → ℝ ↦ fun i ↦ (x i:ℂ))

structure StationaryReduction {n : ℕ} (f : (Fin (n+1) → ℂ) → ℂ) (S R ρ M a : ℝ)
    (Q : RealRotation (n+1)) where
  normalized_analytic : AnalyticOnNhd ℂ (normalizedResidual f S) (closedBall 0 (1/4))
  normalized_bound : ∀ z ∈ closedBall 0 (1/4), ‖normalizedResidual f S z‖ ≤ M
  graph : (Fin n → ℂ) → ℂ
  residual : (Fin n → ℂ) → ℂ
  factor : ((Fin n → ℂ) × ℂ) → ℂ
  spec : ∀ x ∈ ball 0 ρ,
    let g := normalizedResidual f S ∘ rotatedSplitChart Q
    ‖graph x‖ ≤ 3*R/16 ∧ deriv (fun z ↦ g (x,z)) (graph x) = 0 ∧ AnalyticAt ℂ graph x ∧
    (x ∈ realParameterSet n → (graph x).im = 0) ∧
    ‖deriv (deriv (fun z ↦ g (x,z))) (graph x) - (a:ℂ)‖ ≤ a/4 ∧
    residual x = g (x,graph x) ∧ AnalyticAt ℂ residual x ∧ ‖residual x‖ ≤ M ∧
    (x ∈ realParameterSet n → 0 ≤ residual x) ∧ ∀ z ∈ ball 0 (R/4),
    AnalyticAt ℂ factor (x,z) ∧ g (x,z) = residual x + factor (x,z)^2 ∧
    ‖factor (x,z)‖^2 ≤ 2*M ∧ (x ∈ realParameterSet n → z.im = 0 → (factor (x,z)).im = 0)

private theorem positive_quarter_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {θ M : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/8 ∧ ∀ (f : E → ℂ), AnalyticOnNhd ℂ f (closedBall 0 (1/4)) →
      (∀ z ∈ closedBall 0 (1/4), ‖f z‖ ≤ M) → θ ≤ (f 0).re →
      ∃ u : E → ℂ, ∀ z ∈ ball 0 α, AnalyticAt ℂ u z ∧ u z^2=f z ∧ ‖u z‖^2 ≤ M ∧
        ((f z).im = 0 → (u z).im = 0) := by
  let α := min (1/8:ℝ) (θ/(64*(M+1)))
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1/8 := min_le_left ..
  have hαM := (le_div_iff₀ (by positivity : 0 < 64*(M+1))).mp (min_le_right .. : α ≤ θ/(64*(M+1)))
  refine ⟨α,hα,hα₁,?_⟩
  intro f hf hb hval
  have hi : ball (0:E) α ⊆ closedBall 0 (1/4) := (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hpos (z) (hz : z ∈ ball 0 α) : 0 < (f z).re := by
    have H := chart_variation (R := 1/4) (by norm_num : (0:ℝ) < 1/8)
      (fun z hz ↦ hf z (ball_subset_closedBall hz)) (fun z hz ↦ hb z (ball_subset_closedBall hz))
      (x := 0) (by norm_num [mem_ball_zero_iff]) (y := z) (ball_subset_ball (by linarith) hz)
    rw [sub_zero] at H
    have hh := (abs_le.mp ((abs_re_le_norm _).trans H)).1
    rw [sub_re] at hh
    nlinarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hM]
  obtain ⟨u,hu,he,hn,hr⟩ := analytic_sqrt_unit (fun z hz ↦ hf z (hi hz)) hpos
  exact ⟨u,fun z hz ↦ ⟨hu z hz,he z hz,(hn z hz).le.trans (hb z (hi hz)),hr z hz⟩⟩

theorem uniform_stopping_step (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    let A := max 1 (8*max 1 K)
    let M := 81*(4*A^4+2*K)+164*K
    ∃ α R ρ m : ℝ, 0 < α ∧ α ≤ 1/8 ∧ 0 < ρ ∧ ρ ≤ R ∧ R ≤ 1/4 ∧ 0 < m ∧
      ∀ {L : NNReal} {r : ℝ} (f : (Fin (n+1) → ℂ) → ℂ),
        0 < L → 0 < r → StoppingFamily (n+1) f L K →
        ∀ p : FormalMultilinearSeries ℂ (Fin (n+1) → ℂ) ℂ, HasFPowerSeriesAt f p 0 →
        (∀ (i : Fin 4) (v : Fin (n+1) → ℝ), ‖v‖ ≤ 1 →
          |directionalCoeff p (fun j ↦ (v j:ℂ)) i| ≤ (A*r)^(4-i.val)) ∨
        ∃ S : ℝ, r ≤ S ∧ S ≤ (L:ℝ)/8 ∧
          ((∃ u : (Fin (n+1) → ℂ) → ℂ, ∀ z ∈ ball 0 α,
            AnalyticAt ℂ u z ∧ u z^2=normalizedResidual f S z ∧ ‖u z‖^2 ≤ M ∧
            ((normalizedResidual f S z).im = 0 → (u z).im = 0)) ∨
           ∃ (Q : RealRotation (n+1)) (a : ℝ), m ≤ a ∧ Nonempty (StationaryReduction f S R ρ M a Q)) := by
  intro A M
  have hA : 1 ≤ A := le_max_left ..
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨ε,hε,H⟩ := normalized_stopping_alternative (n+1) hK
  let m := 2*(ε/((n:ℝ)+2)^2)*(splitFrameScale n)^2
  have hm : 0 < m := by dsimp [m,splitFrameScale]; positivity
  obtain ⟨η,R,ρ,hη,hR,hρ,hρR,hR₁,hsplit⟩ := normalized_stationary_split (E := Fin n → ℂ) hM hm
  let θ := min ε η
  obtain ⟨α,hα,hα₁,hpos⟩ := positive_quarter_square (E := Fin (n+1) → ℂ) (lt_min hε hη) hM
  refine ⟨α,R,ρ,m,hα,hα₁,hρ,hρR,hR₁,hm,?_⟩
  intro L r f hL hr hf p hp
  rcases H L hL r hr f p hp hf.analytic hf.bound hf.nonnegative with hs | ⟨S,hrs,hSL,ha,hb,hc⟩
  · exact Or.inl hs
  refine Or.inr ⟨S,hrs,hSL,?_⟩
  let g := normalizedResidual f S
  by_cases hv : θ ≤ (g 0).re
  · exact Or.inl (hpos g ha hb hv)
  have heps : (g 0).re < ε := (lt_of_not_ge hv).trans_le (min_le_left ..)
  have heta : (g 0).re ≤ η := (lt_of_not_ge hv).le.trans (min_le_right ..)
  rcases hc with bad | ⟨v,hv',hv''⟩
  · exact (lt_asymm heps bad).elim
  have hnon (x : Fin (n+1) → ℝ) (hx : ‖x‖ ≤ 1/4) : 0 ≤ g (fun i ↦ (x i:ℂ)) :=
    normalized_nonnegative hf (hr.trans_le hrs).le (by linarith) x (hx.trans (by norm_num))
  obtain ⟨Q,a,ham,h₀,hg,hgM,hgn,hess⟩ := exists_normalized_vertical (normalizedResidual_series hp S)
    ha hb hnon hv' hε hv''.le
  obtain ⟨b,v',u,h⟩ := hsplit (g ∘ rotatedSplitChart Q) (realParameterSet n) ⟨0,by ext i; simp⟩
    hg hgM (fun x hx hnorm ↦ by
      obtain ⟨y,rfl⟩ := hx
      apply hgn
      have hh : ‖y‖ ≤ ‖(fun i ↦ (y i:ℂ))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
          simpa only [Complex.norm_real] using (norm_le_pi_norm (fun j ↦ (y j:ℂ)) i)
      exact hh.trans_lt hnorm)
    ((congrArg Complex.re h₀).le.trans heta) a ham hess
  exact Or.inr ⟨Q,a,ham,⟨⟨ha,hb,b,v',u,h⟩⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
