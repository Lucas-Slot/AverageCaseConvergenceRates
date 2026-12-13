import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRoots
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellInflection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskWienerFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! # Four-root preparation of the actual horizontal analytic restriction -/

noncomputable section

open Set Metric
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Absolute horizontal quartic dominance on the double disk gives four roots
and a bounded nonvanishing analytic unit for the original function on the unit disk. -/
theorem analytic_horizontal_four_roots {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2))
    (hreal : NonnegativeDiameter f 2)
    (hbound : ∀ z ∈ closedBall (0:ℂ) 2, ‖f z-z^4‖ ≤ 1/256) :
    ∃ (r : Fin 4 → ℂ) (u : ℂ → ℂ), (∀ i, ‖r i‖ ≤ 1/2) ∧ AnalyticOnNhd ℂ u (ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → 1/2 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2 ∧ f z = u z * ∏ i, (z-r i) := by
  let g (z : ℂ) := f (4*z) - (4*z)^4
  have hscale {z : ℂ} (hz : z ∈ closedBall 0 (1/2)) : 4*z ∈ closedBall 0 2 := by
    rw [mem_closedBall_zero_iff, norm_mul]
    norm_num
    linarith [mem_closedBall_zero_iff.mp hz]
  have hg : AnalyticOnNhd ℂ g (closedBall 0 (1/2)) := fun z hz ↦
    ((hf _ (hscale hz)).comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 4*w) z)).sub (by fun_prop)
  obtain ⟨E, B, hE, _, hab⟩ := complex_disk_wiener_factors true hg (fun z hz ↦ hbound _ (hscale hz))
  have hF (z : ℂ) (hz : ‖z‖ ≤ 1) : f z - z^4 = wienerEval E (z,0) + Complex.I*wienerEval B (z,0) := by
    simpa [g, show 4*(z/4) = z by ring] using hab z 0 hz (by simp)
  have hc := diskReflect_eq (by norm_num : (0:ℝ) < 2) (hf.mono ball_subset_closedBall) hreal
  have hv (z : ℂ) (hz : ‖z‖ ≤ 1) : f z = z^4 + wienerEval E (z,0) := by
    have H := hF z hz
    have H' := congrArg (fun w : ℂ ↦ conj w) (hF (conj z) (by simpa using hz))
    have hr := hc (mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by norm_num)))
    change conj (f (conj z)) = f z at hr
    simp only [map_sub, map_pow, map_add, map_mul, Complex.conj_conj, Complex.conj_I, hr] at H'
    have hE' := wienerEval_conj E (conj z) 0
    have hB' := wienerEval_conj B (conj z) 0
    simp only [Complex.conj_conj, map_zero] at hE' hB'
    rw [← hE', ← hB'] at H'
    linear_combination (H + H') / 2
  obtain ⟨V, hV, hroot⟩ := horizontal_wiener_four_roots E (hE.trans (by norm_num))
  obtain ⟨r, hr, hprod⟩ := hroot 0 (by simp)
  let u (z : ℂ) := (wienerEval V (z,0))⁻¹
  have hVu (z : ℂ) (hz : ‖z‖ ≤ 1) := hV (z,0) (max_le hz (by simp))
  refine ⟨r,u,hr,?_,?_⟩
  · intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have ha := wienerEval_analytic V (z,0) (mem_ball_zero_iff.mpr (max_lt hz' (by simp)))
    apply (ha.comp (f := fun w : ℂ ↦ (w,(0:ℂ))) (by fun_prop)).inv
    exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) (hVu z hz'.le).1))
  · intro z hz
    obtain ⟨hl,hu⟩ := hVu z hz
    have hn : 0 < ‖wienerEval V (z,0)‖ := by linarith
    refine ⟨?_,?_,(hv z hz).trans (hprod z hz)⟩ <;> change _ ≤ _ <;>
      dsimp only [u] <;> rw [norm_inv, inv_eq_one_div]
    · apply (le_div_iff₀ hn).2; linarith
    · apply (div_le_iff₀ hn).2; linarith

/-- The real part of any chosen root is a real center for a conjugation-stable
cluster. Its distance to every root is bounded by the diameter of the cluster. -/
theorem horizontal_real_root_center {f : ℂ → ℂ} {r : Fin 4 → ℂ} {u : ℂ → ℂ} {R δ : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hn : NonnegativeDiameter f R)
    (hr : ∀ i, ‖r i‖ < R) (hu : ∀ z ∈ ball (0:ℂ) R, u z ≠ 0)
    (hfac : ∀ z ∈ ball (0:ℂ) R, f z = u z * ∏ i, (z-r i))
    (hδ : ∀ i j, dist (r i) (r j) ≤ δ) :
    ∀ i, dist (((r 0).re : ℝ):ℂ) (r i) ≤ δ := by
  have h₀ : r 0 ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (hr 0)
  have hc : conj (r 0) ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by simpa using hr 0)
  have hz : f (r 0) = 0 := by
    rw [hfac _ h₀, Finset.prod_eq_zero (Finset.mem_univ (0:Fin 4)) (sub_self _), mul_zero]
  have hrfl := diskReflect_eq hR hf hn hc
  change conj (f (conj (conj (r 0)))) = f (conj (r 0)) at hrfl
  rw [Complex.conj_conj,hz,map_zero,hfac _ hc] at hrfl
  have hprod := (mul_eq_zero.mp hrfl.symm).resolve_left (hu _ hc)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hj' : conj (r 0) = r j := sub_eq_zero.mp hj
  intro i
  have he : (r 0-r i)+(conj (r 0)-r i) = (2:ℂ)*(((r 0).re:ℂ)-r i) := by
    calc _ = (r 0+conj (r 0))-2*r i := by ring
         _ = _ := by rw [Complex.add_conj]; push_cast; ring
  have H := norm_add_le (r 0-r i) (conj (r 0)-r i)
  rw [he,norm_mul,Complex.norm_ofNat,hj'] at H
  rw [dist_eq_norm]
  have h₁ := hδ 0 i
  have h₂ := hδ j i
  rw [dist_eq_norm] at h₁ h₂
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
