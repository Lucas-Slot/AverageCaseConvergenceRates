import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTaylorTail
import Mathlib.Analysis.Analytic.CPolynomialDef

/-! A bounded displacement preserves the leading term of the Taylor polynomial.
Cauchy's estimate for the actual fifth-order remainder then controls the fourth
and fifth Taylor rows at the displaced center of the same sampled function. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_shifted_quartic (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (y : Fin 2 → ℂ) :
    ∃ Q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (fun z ↦ p.partialSum 5 (y+z)) Q 0 ∧
      (∀ v, Q 4 (fun _ ↦ v) = p 4 (fun _ ↦ v)) ∧ Q 5 = 0 := by
  let q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ := fun k ↦ if k < 5 then p k else 0
  have hf (k : ℕ) (hk : 5 ≤ k) : q k = 0 := if_neg (not_lt.mpr hk)
  have he (v : Fin 2 → ℂ) : q.sum v = p.partialSum 5 v := by
    rw [q.sum_of_finite hf]
    apply sum_congr rfl
    intro k hk
    simp only [q,if_pos (mem_range.mp hk)]
  have hs (a : Fin 2 → ℂ) : HasFPowerSeriesAt (fun z ↦ q.sum (a+z)) (q.changeOrigin a) 0 := by
    have H := ((q.changeOrigin a).hasFiniteFPowerSeriesOnBall_of_finite (fun k (hk : 5 ≤ k) ↦
      q.changeOrigin_finite_of_finite hf hk)).toHasFPowerSeriesOnBall.hasFPowerSeriesAt
    simpa only [funext (q.changeOrigin_eval_of_finite hf a)] using H
  refine ⟨q.changeOrigin y,by simpa only [he] using hs y,?_,q.changeOrigin_finite_of_finite hf le_rfl⟩
  have hconst := (q.hasFiniteFPowerSeriesOnBall_changeOrigin (n := 1) 4 (by simpa using hf)).eq_const_of_bound_one y (by simp)
  have hq₀ : HasFPowerSeriesAt q.sum (q.changeOrigin 0) 0 := by simpa only [zero_add] using hs 0
  have hd : HasFPowerSeriesAt 0 (q.changeOrigin 0-q) 0 := by
    simpa only [sub_self] using hq₀.sub (q.hasFiniteFPowerSeriesOnBall_of_finite hf).toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  intro v
  rw [hconst]
  exact sub_eq_zero.mp (hd.apply_eq_zero 4 v)

/-- The error relative to the quartic scale is uniform on every smaller disk. -/
theorem elliptic_parent_quartic_error_subdisk (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {S D τ R : ℝ} (hS : 0 < S) (hL : S ≤ (P.L : ℝ)/2) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S)
    (h₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*τ) (hR : 0 < R) (hRS : R ≤ S) {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (ellipticQuarticRemainder P p) z ∧ ‖ellipticQuarticRemainder P p z‖ ≤ 1460*D*τ*R^4 := by
  obtain ⟨ha,hb⟩ := elliptic_parent_quartic_error P hp hR (hRS.trans hL) (show 0 ≤ D*τ/S by positivity) h₅ hz
  have h₅' : D*τ/S*R ≤ D*τ :=
    (mul_le_mul_of_nonneg_left hRS (by positivity)).trans_eq (div_mul_cancel₀ _ hS.ne')
  have h₆' : P.K*(R/(P.L : ℝ))^2 ≤ D*τ := le_trans (b := P.K*(S/(P.L : ℝ))^2) (by
    gcongr; exact P.bound_nonneg) h₆
  refine ⟨ha,hb.trans ?_⟩
  calc _ = (1458*(D*τ/S*R)+2*(P.K*(R/(P.L : ℝ))^2))*R^4 := by ring
       _ ≤ (1458*(D*τ)+2*(D*τ))*R^4 := by gcongr
       _ = _ := by ring

/-- The bounds keep the physical power of the radius in the fifth row.
Both estimates hold in every complex direction, with its homogeneous norm. -/
theorem elliptic_recentered_high_rows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) (y : Fin 2 → ℂ)
    {q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hq : HasFPowerSeriesAt (fun z ↦ P.f (y+z)) q 0)
    {S D τ : ℝ} (hS : 0 < S) (hL : S ≤ (P.L : ℝ)/2) (hy : ‖y‖ ≤ S/2) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S)
    (h₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*τ) (v : Fin 2 → ℂ) :
    ‖q 4 (fun _ ↦ v)-p 4 (fun _ ↦ v)‖ ≤ 23360*D*τ*‖v‖^4 ∧
      ‖q 5 (fun _ ↦ v)‖ ≤ (46720*D*τ/S)*‖v‖^5 := by
  let R : NNReal := ⟨S/2,by positivity⟩
  have hR : 0 < R := by change 0 < S/2; positivity
  let F (z : Fin 2 → ℂ) := ellipticQuarticRemainder P p (y+z)
  obtain ⟨Q,hQ,hfour,hfive⟩ := elliptic_shifted_quartic p y
  have hF : HasFPowerSeriesAt F (q-Q) 0 := hq.sub hQ
  have hh (z : Fin 2 → ℂ) (hz : z ∈ closedBall 0 (R : ℝ)) :
      AnalyticAt ℂ F z ∧ ‖F z‖ ≤ 1460*D*τ*S^4 := by
    have hz' : ‖z‖ ≤ S/2 := mem_closedBall_zero_iff.mp hz
    obtain ⟨hA,hb⟩ := elliptic_parent_quartic_error_subdisk P hp hS hL hD hτ h₅ h₆ hS le_rfl
      ((norm_add_le y z).trans (by linarith only [hy,hz']))
    exact ⟨hA.comp (analyticAt_const.add analyticAt_id),hb⟩
  have hb := (directional_taylor_control hF hR (fun z hz ↦ (hh z hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hh z hz).2) v).1
  have h₄ := hb 4
  have h₅' := hb 5
  change ‖q 4 (fun _ ↦ v)-Q 4 (fun _ ↦ v)‖ ≤ _ at h₄
  change ‖q 5 (fun _ ↦ v)-Q 5 (fun _ ↦ v)‖ ≤ _ at h₅'
  rw [hfour] at h₄
  rw [hfive,ContinuousMultilinearMap.zero_apply,sub_zero] at h₅'
  exact ⟨h₄.trans_eq (by change 1460*D*τ*S^4*(‖v‖/(S/2))^4 = _; field_simp <;> ring),
    h₅'.trans_eq (by change 1460*D*τ*S^4*(‖v‖/(S/2))^5 = _; field_simp <;> ring)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
