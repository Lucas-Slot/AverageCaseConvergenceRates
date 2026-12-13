import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! Uniqueness of the two disk pieces on a smooth hyperbola. Gluing them
across the intervening annulus gives a bounded entire function. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem disk_piece_constant {A B : ℂ → ℂ} {a : ℂ} {C : ℝ} (ha : ‖a‖ < 1)
    (hA : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ A z)
    (hB : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ B z)
    (hbA : ∀ z, ‖z‖ < 1 → ‖A z‖ ≤ C) (hbB : ∀ z, ‖z‖ < 1 → ‖B z‖ ≤ C)
    (h : ∀ z, ‖a‖ < ‖z‖ → ‖z‖ < 1 → A z = B (a/z)) :
    ∀ z, ‖z‖ < 1 → A z = A 0 := by
  let f (z : ℂ) := if ‖z‖ < 1 then A z else B (a/z)
  have hin (z : ℂ) (hz : ‖z‖ < 1) : f =ᶠ[𝓝 z] A := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with y hy
    exact if_pos hy
  have hout (z : ℂ) (hz : ‖a‖ < ‖z‖) : f =ᶠ[𝓝 z] fun y ↦ B (a/y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz] with y hy
    by_cases hy' : ‖y‖ < 1
    · exact (if_pos hy').trans (h y hy hy')
    · exact if_neg hy'
  have hdiv (z : ℂ) (hz : ‖a‖ < ‖z‖) : ‖a/z‖ < 1 := by
    rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt hz)]
    exact hz
  have hf : Differentiable ℂ f := by
    intro z
    by_cases hz : ‖z‖ < 1
    · exact (hA z hz).congr_of_eventuallyEq (hin z hz)
    · have hlt := ha.trans_le (le_of_not_gt hz)
      have hne := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ a/w) z := by fun_prop (disch := assumption)
      exact ((hB _ (hdiv z hlt)).comp z hd).congr_of_eventuallyEq (hout z hlt)
  have hb : Bornology.IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ < 1
    · rw [(hin z hz).eq_of_nhds]; exact hbA z hz
    · have hlt := ha.trans_le (le_of_not_gt hz)
      rw [(hout z hlt).eq_of_nhds]; exact hbB _ (hdiv z hlt)
  intro z hz
  exact (hin z hz).eq_of_nhds.symm.trans ((hf.apply_eq_apply_of_bounded hb z 0).trans
    (hin 0 (by simp)).eq_of_nhds)

theorem hyperbola_disk_pieces {A B : ℂ → ℂ} {a : ℂ} {C : ℝ} (ha₀ : a ≠ 0) (ha : ‖a‖ < 1)
    (hA : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ A z)
    (hB : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ B z)
    (hbA : ∀ z, ‖z‖ < 1 → ‖A z‖ ≤ C) (hbB : ∀ z, ‖z‖ < 1 → ‖B z‖ ≤ C)
    (h : ∀ z, ‖a‖ < ‖z‖ → ‖z‖ < 1 → A z = B (a/z)) :
    ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → A x = B y := by
  have hapos := norm_pos_iff.mpr ha₀
  have hswap (z : ℂ) (hz : ‖a‖ < ‖z‖) (hz' : ‖z‖ < 1) : B z = A (a/z) := by
    have hz₀ := hapos.trans hz
    have h₁ : ‖a‖ < ‖a/z‖ := by
      rw [norm_div, lt_div_iff₀ hz₀]
      exact mul_lt_of_lt_one_right hapos hz'
    have h₂ : ‖a/z‖ < 1 := by rw [norm_div, div_lt_one hz₀]; exact hz
    simpa [ha₀] using (h _ h₁ h₂).symm
  have H := disk_piece_constant ha hA hB hbA hbB h
  have J := disk_piece_constant ha hB hA hbB hbA hswap
  let m := (‖a‖+1)/2
  have hm : 0 < m := by dsimp [m]; positivity
  have hlow : ‖a‖ < ‖(m : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hm.le]; dsimp [m]; linarith
  have hhigh : ‖(m : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hm.le]; dsimp [m]; linarith
  have hm' : ‖a/(m : ℂ)‖ < 1 := by rw [norm_div, div_lt_one (hapos.trans hlow)]; exact hlow
  intro x y hx hy
  exact (H x hx).trans ((H _ hhigh).symm.trans ((h _ hlow hhigh).trans ((J _ hm').trans (J y hy).symm)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
