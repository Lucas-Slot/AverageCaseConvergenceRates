import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! Removing conjugate pairs, including double zeros on the real diameter. -/

noncomputable section

open Set Metric Filter Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem blaschke_ne_of_ne {R : ℝ} {a z : ℂ} (ha : a ∈ ball 0 R) (hz : z ∈ closedBall 0 R)
    (hza : z ≠ a) : blaschke R a z ≠ 0 :=
  div_ne_zero (mul_ne_zero (by exact_mod_cast (pos_of_mem_ball ha).ne') (sub_ne_zero.mpr hza))
    (blaschke_denominator_ne ha hz)

theorem blaschke_conj_real (R : ℝ) (a : ℂ) (t : ℝ) :
    blaschke R (conj a) t = conj (blaschke R a t) := by
  simp [blaschke]

private theorem residual_nonneg {R : ℝ} {a : ℂ} {f g : ℂ → ℂ}
    (ha : a ∈ ball 0 R) (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hn : NonnegativeDiameter f R)
    (he : ∀ t : ℝ, (t : ℂ) ∈ ball 0 R → ((‖blaschke R a t‖ ^ 2 : ℝ) : ℂ) * g t = f t) :
    NonnegativeDiameter g R := by
  intro x hx
  have H (t : ℝ) (ht : (t : ℂ) ∈ ball 0 R) (ht' : t ≠ a.re) : 0 ≤ g t := by
    have hne : (t : ℂ) ≠ a := fun h ↦ ht' (congrArg Complex.re h)
    have hpos : 0 < ‖blaschke R a t‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (blaschke_ne_of_ne ha (ball_subset_closedBall ht) hne))
    have hr := congrArg Complex.re (he t ht)
    have hi := congrArg Complex.im (he t ht)
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at hr hi
    have h := Complex.nonneg_iff.mp (hn t ht)
    apply Complex.nonneg_iff.mpr
    constructor
    · exact nonneg_of_mul_nonneg_right (hr.symm ▸ h.1) hpos
    · exact (mul_eq_zero.mp (hi.trans h.2.symm)).resolve_left hpos.ne' |>.symm
  have hc : Tendsto (fun t : ℝ ↦ g t) (𝓝[≠] x) (𝓝 (g x)) :=
    (((hg _ hx).continuousAt.comp Complex.continuous_ofReal.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] x, t ≠ a.re := by
    by_cases h : x = a.re
    · rw [← h]
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)
  have hevt : ∀ᶠ t : ℝ in 𝓝[≠] x, 0 ≤ g t := by
    have hv : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball 0 R :=
      (continuous_ofReal.tendsto x) (isOpen_ball.mem_nhds hx)
    filter_upwards [hne, mem_nhdsWithin_of_mem_nhds hv] with t ht ht'
    exact H t ht' ht
  apply Complex.nonneg_iff.mpr
  refine ⟨ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hc)
    (hevt.mono fun t ht ↦ (Complex.nonneg_iff.mp ht).1), ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    (continuous_im.continuousAt.tendsto.comp hc)
  exact hevt.mono fun t ht ↦ (Complex.nonneg_iff.mp ht).2

/-- One step removes one conjugate pair and preserves both the input amplitude bound
and nonnegativity. A real zero contributes two successive divisions at the same point. -/
theorem remove_disk_zero_pair {f : ℂ → ℂ} {R M : ℝ} {a : ℂ}
    (ha : a ∈ ball 0 R) (hz : f a = 0) (han : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hn : NonnegativeDiameter f R) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 R) ∧ NonnegativeDiameter g R ∧
      (∀ z ∈ closedBall 0 R, ‖g z‖ ≤ M) ∧
      (∀ z ∈ closedBall 0 R, blaschke R a z * blaschke R (conj a) z * g z = f z) := by
  have hac : conj a ∈ ball 0 R := by simpa [mem_ball_zero_iff] using ha
  let f₁ := removeDiskZero R a f
  have h₁ : AnalyticOnNhd ℂ f₁ (closedBall 0 R) := fun z h ↦ removeDiskZero_analytic (han z h)
  have hb₁ := removeDiskZero_norm_le ha hz han (fun z h ↦ hb z (sphere_subset_closedBall h))
  have hz₁ : f₁ (conj a) = 0 := by
    by_cases h : conj a = a
    · have hreal := Complex.conj_eq_iff_re.mp h
      rw [h]
      have hd : deriv f a = 0 := by
        have := deriv_zero_on_diameter (x := a.re) (hreal ▸ ha) (hreal ▸ han a (ball_subset_closedBall ha))
          hn (hreal ▸ hz)
        rwa [hreal] at this
      simp [f₁, removeDiskZero, dslope_same, hd]
    · have he := diskReflect_eq (pos_of_mem_ball ha) (han.mono ball_subset_closedBall) hn hac
      change conj (f (conj (conj a))) = f (conj a) at he
      simp [hz] at he
      have hh := blaschke_removeDiskZero ha hz (ball_subset_closedBall hac)
      exact (mul_eq_zero.mp (hh.trans he.symm)).resolve_left
        (blaschke_ne_of_ne ha (ball_subset_closedBall hac) h)
  let g := removeDiskZero R (conj a) f₁
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := fun z h ↦ removeDiskZero_analytic (h₁ z h)
  have he (z) (h : z ∈ closedBall 0 R) :
      blaschke R a z * blaschke R (conj a) z * g z = f z := by
    rw [mul_assoc, show blaschke R (conj a) z * g z = f₁ z from blaschke_removeDiskZero hac hz₁ h]
    exact blaschke_removeDiskZero ha hz h
  refine ⟨g, hg, ?_, removeDiskZero_norm_le hac hz₁ h₁ (fun z h ↦ hb₁ z (sphere_subset_closedBall h)), he⟩
  apply residual_nonneg ha (hg.mono ball_subset_closedBall) hn
  intro t ht
  have H := he (t : ℂ) (ball_subset_closedBall ht)
  simpa only [blaschke_conj_real, Complex.mul_conj', Complex.ofReal_pow] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
