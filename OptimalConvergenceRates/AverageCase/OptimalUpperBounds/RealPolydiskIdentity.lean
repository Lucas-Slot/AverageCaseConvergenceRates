import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A holomorphic function on a complex polydisk is determined by its values
on the real slice. Each coordinate uses the one-variable identity theorem. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem eqOn_disk_of_real {R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (he : ∀ t : ℝ, ‖t‖ < R → f t = g t) : EqOn f g (ball 0 R) := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self hR)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min R ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have h₁ : t < R := by dsimp [t]; linarith [min_le_left R ε]
  have h₂ : t < ε := by dsimp [t]; linarith [min_le_right R ε]
  exact ⟨(t:ℂ),⟨he t (by rwa [Real.norm_of_nonneg ht.le]),by simpa using ht.ne'⟩,
    by simpa [dist_comm,dist_zero_right,Real.norm_of_nonneg ht.le] using h₂⟩

theorem eqOn_polydisk_of_real {n : ℕ} {R : ℝ} (hR : 0 < R) {f g : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (he : ∀ x : Fin n → ℝ, ‖x‖ < R → f (realSlice x) = g (realSlice x)) : EqOn f g (ball 0 R) := by
  classical
  have H (s : Finset (Fin n)) (z : Fin n → ℂ) (hz : z ∈ ball 0 R)
      (hr : ∀ i ∉ s, (z i).im = 0) : f z = g z := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      let x i := (z i).re
      have h : realSlice x = z := funext fun i ↦ Complex.ext rfl (hr i (by simp)).symm
      rw [← h] at hz ⊢
      exact he x (by simpa [mem_ball_zero_iff,norm_realSlice_eq] using hz)
    | @insert i s hi ih =>
      let φ (w : ℂ) := Function.update z i w
      have ha (w : ℂ) : AnalyticAt ℂ φ w := by
        apply analyticAt_pi_iff.mpr
        intro j
        by_cases hj : j = i
        · subst j
          simp only [φ,Function.update_self]
          exact analyticAt_id
        · simpa [φ,Function.update_of_ne hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ z j) w)
      have hm (w) (hw : w ∈ ball 0 R) : φ w ∈ ball 0 R := by
        apply mem_ball_zero_iff.mpr
        apply (pi_norm_lt_iff hR).mpr
        intro j
        by_cases hj : j = i
        · subst j
          simpa [φ] using mem_ball_zero_iff.mp hw
        · simpa [φ,Function.update_of_ne hj] using (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.mp hz)
      have h := eqOn_disk_of_real (f := f ∘ φ) (g := g ∘ φ) hR
        (fun w hw ↦ (hf _ (hm w hw)).comp (ha w)) (fun w hw ↦ (hg _ (hm w hw)).comp (ha w)) (by
          intro t ht
          apply ih (φ (t:ℂ)) (hm _ (mem_ball_zero_iff.mpr (by simpa using ht)))
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [φ]
          · simpa [φ,Function.update_of_ne hji] using hr j (by simp [hji,hj]))
      have hh := h (mem_ball_zero_iff.mpr ((norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp hz)))
      simpa [Function.comp_def,φ] using hh
  exact fun z hz ↦ H Finset.univ z hz (by simp)

theorem eqOn_product_of_real {n k : ℕ} {R : ℝ} (hR : 0 < R)
    {f g : (Fin n → ℂ) × (Fin k → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (he : ∀ (x : Fin n → ℝ) (w : Fin k → ℝ), ‖x‖ < R → ‖w‖ < R →
      f (realSlice x,realSlice w) = g (realSlice x,realSlice w)) : EqOn f g (ball 0 R) := by
  have hm {x : Fin n → ℂ} {w : Fin k → ℂ} (hx : x ∈ ball 0 R) (hw : w ∈ ball 0 R) :
      (x,w) ∈ ball 0 R := mem_ball_zero_iff.mpr (max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hw))
  have hs (x : Fin n → ℝ) (hx : ‖x‖ < R) : realSlice x ∈ ball 0 R := by rwa [mem_ball_zero_iff,norm_realSlice_eq]
  have H (x : Fin n → ℝ) (hx : ‖x‖ < R) := eqOn_polydisk_of_real (f := fun z ↦ f (realSlice x,z))
    (g := fun z ↦ g (realSlice x,z)) hR (fun w hw ↦ (hf _ (hm (hs x hx) hw)).comp (analyticAt_const.prod analyticAt_id))
    (fun w hw ↦ (hg _ (hm (hs x hx) hw)).comp (analyticAt_const.prod analyticAt_id)) (fun w hw ↦ he x w hx hw)
  rintro ⟨x,w⟩ h
  obtain ⟨hx,hw⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp h)
  have hw' := mem_ball_zero_iff.mpr hw
  exact eqOn_polydisk_of_real (f := fun z ↦ f (z,w)) (g := fun z ↦ g (z,w)) hR
    (fun z hz ↦ (hf _ (hm hz hw')).comp (f := fun u ↦ (u,w)) (analyticAt_id.prod analyticAt_const))
    (fun z hz ↦ (hg _ (hm hz hw')).comp (f := fun u ↦ (u,w)) (analyticAt_id.prod analyticAt_const))
    (fun z hz ↦ H z hz hw') (mem_ball_zero_iff.mpr hx)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
