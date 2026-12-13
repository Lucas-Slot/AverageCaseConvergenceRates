import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAnalyticConicDivision

/-! The maximum modulus principle on the two coordinate disks bounds the
analytic double quotient independently of the size of the conic neck. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_bidisk_max_bound {b M : ℝ} (hb : 0 < b) {F : ℂ × ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 b))
    (hbound : ∀ u v : ℂ, ‖u‖=b → ‖v‖=b → ‖F (u,v)‖ ≤ M) :
    ∀ x ∈ closedBall (0 : ℂ × ℂ) b, ‖F x‖ ≤ M := by
  have H (u : ℂ) (hu : ‖u‖=b) (v : ℂ) (hv : ‖v‖ ≤ b) : ‖F (u,v)‖ ≤ M := by
    apply disk_max_bound hb (f := fun w ↦ F (u,w)) _ _ v (mem_closedBall_zero_iff.mpr hv)
    · exact fun w hw ↦ (hF (u,w) (mem_closedBall_zero_iff.mpr (max_le hu.le (mem_closedBall_zero_iff.mp hw)))).comp
        (f := fun w : ℂ ↦ (u,w)) (analyticAt_const.prod analyticAt_id)
    · exact fun w hw ↦ hbound u w hu (by simpa [mem_sphere] using hw)
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := max_le_iff.mp (mem_closedBall_zero_iff.mp h)
  apply disk_max_bound hb (f := fun w ↦ F (w,v)) _ _ u (mem_closedBall_zero_iff.mpr hu)
  · exact fun w hw ↦ (hF (w,v) (mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp hw) hv))).comp
      (f := fun w : ℂ ↦ (w,v)) (analyticAt_id.prod analyticAt_const)
  · exact fun w hw ↦ H w (by simpa [mem_sphere] using hw) v hv

theorem elliptic_bounded_conic_division {a : ℂ} (ha : a ≠ 0) {b L M : ℝ} (hb : 0 < b) (hbL : b < L)
    (hab : ‖a‖ < b^2) {F : ℂ × ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (ball 0 L))
    (hbound : ∀ x ∈ closedBall (0 : ℂ × ℂ) b, ‖F x‖ ≤ M)
    (ht : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.1*x.2=a → F x=0)
    (hr : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.1*x.2=a → HasDerivAt (fun t : ℂ ↦ F ((1+t) • x)) 0 0) :
    ∃ Q : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q (ball 0 L) ∧ (∀ x ∈ ball (0 : ℂ × ℂ) L, (x.1*x.2-a)^2*Q x=F x) ∧
      ∀ x ∈ closedBall (0 : ℂ × ℂ) b, ‖Q x‖ ≤ M/(b^2-‖a‖)^2 := by
  obtain ⟨Q,hQ,hdiv⟩ := elliptic_analytic_conic_division ha isOpen_ball hF ht hr
  refine ⟨Q,hQ,hdiv,elliptic_bidisk_max_bound hb (hQ.mono (closedBall_subset_ball hbL)) ?_⟩
  intro u v hu hv
  have hx : (u,v) ∈ closedBall (0 : ℂ × ℂ) b := mem_closedBall_zero_iff.mpr (max_le hu.le hv.le)
  have he := congrArg norm (hdiv (u,v) (closedBall_subset_ball hbL hx))
  simp only [norm_mul,norm_pow] at he
  have hd := norm_sub_norm_le (u*v) a
  rw [norm_mul,hu,hv,←sq] at hd
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hab))).mpr
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hd 2) (norm_nonneg _)).trans_eq he).trans (hbound _ hx)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
