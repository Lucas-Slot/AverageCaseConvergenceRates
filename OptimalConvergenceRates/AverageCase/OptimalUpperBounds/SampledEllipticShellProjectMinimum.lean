import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRejectedChord

/-! # The nonnegative projective minimum of the actual signed quotients -/

noncomputable section
open Set Metric Complex Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_project_signed_minimum (f : ℂ → ℝ) (P : ℂ → ℝ → ℝ) (m : ℂ → ℝ) (v : ℂ)
    {S : ℝ} (hS : 0<S) (hmin : ∀ z : ℂ, ‖z-v‖≤S → f v≤f z)
    (hP : ∀ w : ℂ, ‖w‖=1 → ContinuousAt (P w) 0 ∧
      ∀ q : ℝ, f (v+(q:ℂ)*w)-f v=q^2*P w q)
    (hm : ∀ w : ℂ, ‖w‖=1 → |m w|≤S ∧ ∀ q : ℝ, |q|≤S → P w (m w)≤P w q) :
    ∃ F : ℂ → ℝ, (∀ z, 0≤F z) ∧ (∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z) ∧
      (∀ w : ℂ, ‖w‖=1 → F w=P w (m w)) ∧
      ∀ z : ℂ, ‖z-v‖≤S → F (z-v) ≤ ‖z-v‖^2*(f z-f v) := by
  let G (w : ℂ) := P w (m w)
  have he {w : ℂ} (hw : ‖w‖=1) (q : ℝ) : P (-w) (-q)=P w q := by
    have hw' : ‖-w‖=1 := by simpa using hw
    have H (s : ℝ) (hs : s≠0) : P (-w) (-s)=P w s := by
      have hh := (hP (-w) hw').2 (-s)
      rw [Complex.ofReal_neg,neg_mul_neg,neg_sq] at hh
      exact mul_left_cancel₀ (pow_ne_zero 2 hs) (hh.symm.trans ((hP w hw).2 s))
    by_cases hq : q=0
    · subst q
      have h₁ : Tendsto (fun s : ℝ ↦ P (-w) (-s)) (𝓝[>] 0) (𝓝 (P (-w) 0)) := by
        have hh : ContinuousAt (P (-w)) (-(0:ℝ)) := by simpa using (hP (-w) hw').1
        have hhh := (hh.comp (f:=fun x : ℝ ↦ -x) continuousAt_neg).continuousWithinAt (s:=Ioi (0:ℝ))
        change Tendsto (fun s : ℝ ↦ P (-w) (-s)) (𝓝[>] 0) (𝓝 (P (-w) (-(0:ℝ)))) at hhh
        simpa only [neg_zero] using hhh
      have h₂ : Tendsto (P w) (𝓝[>] 0) (𝓝 (P w 0)) := (hP w hw).1.continuousWithinAt
      have hv : (fun s : ℝ ↦ P (-w) (-s)) =ᶠ[𝓝[>] 0] P w := by
        filter_upwards [self_mem_nhdsWithin] with s hs using H s (ne_of_gt hs)
      simpa using tendsto_nhds_unique (h₁.congr' hv) h₂
    · exact H q hq
  have heven {w : ℂ} (hw : ‖w‖=1) : G (-w)=G w := by
    have hw' : ‖-w‖=1 := by simpa using hw
    apply le_antisymm
    · exact ((hm (-w) hw').2 (-(m w)) (by simpa using (hm w hw).1)).trans_eq (he hw _)
    · apply ((hm w hw).2 (-(m (-w))) (by simpa using (hm (-w) hw').1)).trans_eq
      simpa using he hw' (m (-w))
  have hpos {w : ℂ} (hw : ‖w‖=1) (q : ℝ) (hq : |q|≤S) : 0≤P w q := by
    have H (s : ℝ) (hs : |s|≤S) (hs' : s≠0) : 0≤P w s := by
      have hh := hmin (v+(s:ℂ)*w) (by simpa [norm_mul,hw,Real.norm_eq_abs] using hs)
      exact nonneg_of_mul_nonneg_right (((hP w hw).2 s) ▸ sub_nonneg.mpr hh) (sq_pos_of_ne_zero hs')
    by_cases hq' : q=0
    · subst q
      apply ge_of_tendsto ((hP w hw).1.continuousWithinAt : Tendsto (P w) (𝓝[>] 0) (𝓝 _))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hS)] with s hs ht
      exact H s (by simpa [Real.norm_eq_abs] using (mem_ball_zero_iff.mp ht).le) (ne_of_gt hs)
    · exact H q hq hq'
  let u (z : ℂ) := z/(‖z‖:ℂ)
  have hu {z : ℂ} (hz : z≠0) : ‖u z‖=1 := by simp [u,hz]
  have hid {z : ℂ} (hz : z≠0) : (‖z‖:ℂ)*u z=z := by dsimp [u]; field_simp [hz]
  let F (z : ℂ) := ‖z‖^4*G (u z)
  have HFneg (z : ℂ) : F (-z)=F z := by
    by_cases hz : z=0
    · simp [hz]
    · have h : u (-z) = -u z := by simp [u,neg_div]
      simp only [F,norm_neg,h,heven (hu hz)]
  have HFpos (r : ℝ) (hr : 0<r) (z : ℂ) : F ((r:ℂ)*z)=r^4*F z := by
    by_cases hz : z=0
    · simp [hz,F]
    have hn : ‖(r:ℂ)*z‖=r*‖z‖ := by simp [norm_mul,Real.norm_of_nonneg hr.le]
    have h : u ((r:ℂ)*z)=u z := by dsimp [u]; rw [hn]; push_cast; field_simp [hr.ne',hz]
    simp only [F,hn,h,mul_pow]; ring
  refine ⟨F,?_,?_,?_,?_⟩
  · intro z
    by_cases hz : z=0
    · simp [hz,F]
    · exact mul_nonneg (pow_nonneg (norm_nonneg _) 4) (hpos (hu hz) _ (hm _ (hu hz)).1)
  · intro r z
    rcases lt_trichotomy r 0 with hr|rfl|hr
    · have HH := HFpos (-r) (neg_pos.mpr hr) z
      rwa [Complex.ofReal_neg,neg_mul,HFneg,show (-r)^4=r^4 by ring] at HH
    · simp [F]
    · exact HFpos r hr z
  · intro w hw
    simp [F,u,G,hw]
  · intro z hz
    by_cases he : z-v=0
    · simp [he,F]
    have H := (hm _ (hu he)).2 ‖z-v‖ (by rwa [abs_of_nonneg (norm_nonneg _)])
    have HH := (hP _ (hu he)).2 ‖z-v‖
    rw [hid he,show v+(z-v)=z by abel] at HH
    change ‖z-v‖^4*G (u (z-v))≤_
    change G (u (z-v)) ≤ _ at H
    rw [HH]
    nlinarith only [mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg (z-v)) 4)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
