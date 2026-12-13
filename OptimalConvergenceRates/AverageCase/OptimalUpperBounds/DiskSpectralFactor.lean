import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskZeroPair

/-! Spectral factorization on a disk with the boundary amplitude bound. -/

noncomputable section

open Set Metric Filter Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def HasDiskFactor (f : ℂ → ℂ) (R M : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖H z‖ ^ 2 ≤ M) ∧
    ∀ x : ℝ, (x : ℂ) ∈ ball 0 R → ‖H x‖ ^ 2 = ‖f x‖

private theorem finite_disk_order {f : ℂ → ℂ} {R : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    {w z : ℂ} (hw : w ∈ ball 0 R) (hn : f w ≠ 0) (hz : z ∈ ball 0 R) :
    analyticOrderAt f z ≠ ⊤ := by
  intro h
  exact hn ((hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected hz (analyticOrderAt_eq_top.mp h)) hw)

private theorem factor_with_finite_zeros {R M : ℝ} (hR : 0 < R) (S : Finset ℂ)
    (hS : ∀ a ∈ S, a ∈ ball 0 R) (w : ℂ) (hw : w ∈ ball 0 R) (N : ℕ) :
    ∀ f : ℂ → ℂ, (∑ z ∈ S, analyticOrderNatAt f z) = N →
      AnalyticOnNhd ℂ f (closedBall 0 R) → NonnegativeDiameter f R →
      (∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) → f w ≠ 0 →
      (∀ z ∈ ball 0 R, f z = 0 → z ∈ S) → HasDiskFactor f R M := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f hN hf hn hb hw' hzeros
    by_cases hfree : ∀ z ∈ ball 0 R, f z ≠ 0
    · obtain ⟨H, hH, hsq⟩ := analytic_sqrt_disk hR (hf.mono ball_subset_closedBall) hfree
      exact ⟨H, hH, fun z hz ↦ (hsq z hz).2.le.trans (hb z (ball_subset_closedBall hz)),
        fun x hx ↦ (hsq _ hx).2⟩
    push_neg at hfree
    obtain ⟨a, ha, haz⟩ := hfree
    obtain ⟨g, hg, hgn, hgb, he⟩ := remove_disk_zero_pair ha haz hf hn hb
    let P := blaschke R a * blaschke R (conj a)
    have hac : conj a ∈ ball 0 R := by simpa [mem_ball_zero_iff] using ha
    have hP : AnalyticOnNhd ℂ P (ball 0 R) :=
      ((blaschke_analytic ha).mul (blaschke_analytic hac)).mono ball_subset_closedBall
    have he' (z) (hz : z ∈ ball 0 R) : P z * g z = f z := he z (ball_subset_closedBall hz)
    have hgw : g w ≠ 0 := by intro h; exact hw' (by rw [← he' w hw, h, mul_zero])
    have hPw : P w ≠ 0 := by intro h; exact hw' (by rw [← he' w hw, h, zero_mul])
    have ho (z) (hz : z ∈ ball 0 R) :
        analyticOrderNatAt f z = analyticOrderNatAt P z + analyticOrderNatAt g z := by
      have hh : P * g =ᶠ[𝓝 z] f := by
        filter_upwards [isOpen_ball.mem_nhds hz] with u hu
        exact he' u hu
      change (analyticOrderAt f z).toNat = _
      rw [← analyticOrderAt_congr hh]
      exact analyticOrderNatAt_mul (hP z hz) (hg z (ball_subset_closedBall hz))
        (finite_disk_order hP hw hPw hz) (finite_disk_order (hg.mono ball_subset_closedBall) hw hgw hz)
    have hPa : analyticOrderNatAt P a ≠ 0 := by
      have H : analyticOrderAt P a ≠ 0 := (hP a ha).analyticOrderAt_ne_zero.mpr (by simp [P, blaschke])
      intro hh
      apply H
      rw [← Nat.cast_analyticOrderNatAt (finite_disk_order hP hw hPw ha), hh, Nat.cast_zero]
    have hlt : (∑ z ∈ S, analyticOrderNatAt g z) < N := by
      rw [← hN]
      apply Finset.sum_lt_sum
      · intro z hz
        rw [ho z (hS z hz)]
        omega
      · exact ⟨a, hzeros a ha haz, by rw [ho a ha]; omega⟩
    obtain ⟨H, hH, hHb, hHr⟩ := ih _ hlt g rfl hg hgn hgb hgw
      (fun z hz h ↦ hzeros z hz (by rw [← he' z hz, h, mul_zero]))
    refine ⟨blaschke R a * H, ((blaschke_analytic ha).mono ball_subset_closedBall).mul hH, ?_, ?_⟩
    · intro z hz
      have hh := blaschke_norm_le_one ha z (ball_subset_closedBall hz)
      simp only [Pi.mul_apply, norm_mul, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (blaschke R a z)])).trans (hHb z hz)
    · intro x hx
      have heq := congrArg norm (he' (x : ℂ) hx)
      simp only [P, Pi.mul_apply, blaschke_conj_real, norm_mul, norm_conj] at heq
      rw [Pi.mul_apply, norm_mul, mul_pow, hHr _ hx, sq]
      exact heq

/-- Every nonnegative real-on-real holomorphic disk function has a bounded holomorphic
factor whose squared modulus on the real diameter equals the given function's norm. -/
theorem disk_spectral_factor {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hn : NonnegativeDiameter f R)
    (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖H z‖ ^ 2 ≤ M) ∧
      ∀ x : ℝ, (x : ℂ) ∈ ball 0 R → ‖H x‖ ^ 2 = ‖f x‖ := by
  classical
  by_cases h : ∀ z ∈ ball 0 R, f z = 0
  · have hM := (norm_nonneg _).trans (hb 0 (ball_subset_closedBall (mem_ball_self hR)))
    exact ⟨fun _ ↦ 0, fun _ _ ↦ analyticAt_const, fun _ _ ↦ by simpa using hM,
      fun x hx ↦ by simp [h _ hx]⟩
  push_neg at h
  obtain ⟨w, hw, hw'⟩ := h
  have hd := hf.preimage_zero_mem_codiscreteWithin hw' (ball_subset_closedBall hw)
    (Metric.isConnected_closedBall hR.le)
  have hfin := (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin hd
  have hz : Set.Finite {z ∈ ball (0 : ℂ) R | f z = 0} := by
    apply hfin.subset
    intro z h
    exact ⟨ball_subset_closedBall h.1, by simpa using h.2⟩
  let S := hz.toFinset
  have hS (z) : z ∈ S ↔ z ∈ ball (0 : ℂ) R ∧ f z = 0 := hz.mem_toFinset
  exact factor_with_finite_zeros hR S (fun z h ↦ ((hS z).mp h).1) w hw _ f rfl hf hn hb hw'
    (fun z h h' ↦ (hS z).mpr ⟨h, h'⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
