import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularBoundaryValues

/-! Positive and negative disk pieces of a holomorphic annular trace.
The two amplitude estimates use the respective boundary norm and are
uniform as the neck shrinks. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem conic_laurent_split_sub_disk {a : ℂ} (ha : a ≠ 0) (ha₁ : ‖a‖ < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1 \ ball 0 ‖a‖))
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 ‖a‖))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hout : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ U)
    (hin : ∀ z ∈ sphere (0:ℂ) ‖a‖, ‖f z - g z‖ ≤ V) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ N (ball 0 1) ∧ N 0 = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖P z‖ ≤ 2*U ∧ ‖N z‖ ≤ 2*V*‖z‖) ∧
      ∀ z : ℂ, ‖a‖ < ‖z‖ → ‖z‖ < 1 → f z = P z+N (a/z) := by
  let r := ‖a‖
  have hr : 0 < r := norm_pos_iff.mpr ha
  have hi (R : ℝ) (hR : R = r ∨ R = 1) : CircleIntegrable f 0 R := by
    have H : sphere (0:ℂ) R ⊆ closedBall 0 1 \ ball 0 r := by
      intro z hz
      have hh : ‖z‖ = R := by simpa [mem_sphere] using hz
      refine ⟨mem_closedBall_zero_iff.mpr ?_, fun h ↦ ?_⟩
      · rcases hR with h|h <;> rw [hh,h] <;> first | exact ha₁.le | rfl
      · have hb := mem_ball_zero_iff.mp h
        rcases hR with h|h <;> dsimp only [r] at * <;> linarith
    have hn : 0 ≤ R := by rcases hR with h|h <;> rw [h] <;> positivity
    exact (hf.continuousOn.mono H).circleIntegrable hn
  let P := boundaryCauchy f 1
  let N (v : ℂ) := if v=0 then 0 else -boundaryCauchy f r (a/v)
  have hn : N 0 = 0 := ite_eq_left rfl
  have hn₁ {v : ℂ} (hv : v ≠ 0) (h : ‖v‖ < 1) : r < ‖a/v‖ := by
    rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr hv)]
    exact mul_lt_of_lt_one_right hr h
  have hp (v : ℂ) (hv : v ∈ ball 0 1) : DifferentiableAt ℂ P v :=
    boundaryCauchy_diff zero_le_one (hi _ (Or.inr rfl)) (mem_ball_zero_iff.mp hv).ne
  have hdiff {v : ℂ} (h : v ≠ 0) (hv : ‖v‖ < 1) : DifferentiableAt ℂ N v := by
    have H := (boundaryCauchy_diff hr.le (hi _ (Or.inl rfl)) (hn₁ h hv).ne').neg.comp v
      ((differentiableAt_const a).div differentiableAt_id h)
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with z hz using ite_eq_right hz
  have hnb {v : ℂ} (hv : ‖v‖ ≤ 1/2) : ‖N v‖ ≤ 2*V*‖v‖ := by
    by_cases h : v=0
    · simp [h,hn]
    have hn' := norm_pos_iff.mpr h
    let d := r/(2*‖v‖)
    have hd : 0 < d := div_pos hr (by positivity)
    have hsep : d ≤ |r-‖a/v‖| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hn₁ h (hv.trans_lt (by norm_num))).le), norm_div]
      dsimp only [d,r]
      field_simp
      linarith only [hv]
    rw [show N v = -boundaryCauchy f r (a/v) from ite_eq_right h,norm_neg]
    rw [← boundaryCauchy_sub_disk hr.le (hi r (Or.inl rfl)) hg (hn₁ h (hv.trans_lt (by norm_num)))]
    apply (boundaryCauchy_bound hr.le hd hsep hin).trans
    dsimp only [d]
    apply le_of_eq
    field_simp [hr.ne']
    <;> ring
  have hcont : ContinuousAt N 0 := by
    rw [ContinuousAt, hn, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ) < 1/2) (x := (0:ℂ)))] with z hz
      exact hnb (mem_ball_zero_iff.mp hz).le
    · have hscaled : Continuous (fun z : ℂ ↦ 2 * V * ‖z‖) := by fun_prop
      simpa using hscaled.tendsto 0
  refine ⟨P,N,(fun z hz ↦ ?_),?_,hn,?_,?_⟩
  · exact (DifferentiableOn.analyticOnNhd (fun w hw ↦ (hp w hw).differentiableWithinAt) isOpen_ball) z hz
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds
      (mem_ball_self (x := (0:ℂ)) zero_lt_one))).mp
    exact ⟨fun z hz ↦ (hdiff hz.2 (mem_ball_zero_iff.mp hz.1)).differentiableWithinAt,hcont⟩
  · intro z hz
    refine ⟨?_,hnb hz⟩
    have hs : (1/2:ℝ) ≤ |1-‖z‖| := by rw [abs_of_nonneg (by linarith)]; linarith
    exact (boundaryCauchy_bound (by norm_num) (by norm_num : (0:ℝ)<1/2) hs hout).trans_eq (by ring)
  · intro z hz hz'
    have hzne : z ≠ 0 := norm_pos_iff.mp (hr.trans hz)
    have inv : a/(a/z) = z := by field_simp
    rw [show N (a/z) = -boundaryCauchy f r (a/(a/z)) from ite_eq_right (div_ne_zero ha hzne),inv]
    exact (annular_boundary_difference hr hf hz hz').symm

/-- The two boundary suprema control the disk pieces separately. -/
theorem conic_laurent_split {a : ℂ} (ha : a ≠ 0) (ha₁ : ‖a‖ < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1 \ ball 0 ‖a‖))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hout : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ U)
    (hin : ∀ z ∈ sphere (0:ℂ) ‖a‖, ‖f z‖ ≤ V) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ N (ball 0 1) ∧ N 0 = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖P z‖ ≤ 2*U ∧ ‖N z‖ ≤ 2*V*‖z‖) ∧
      ∀ z : ℂ, ‖a‖ < ‖z‖ → ‖z‖ < 1 → f z = P z+N (a/z) := by
  apply conic_laurent_split_sub_disk ha ha₁ hf (g := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const)
    hU hV hout
  simpa using hin

/-- The negative part extends holomorphically to the inner boundary: close to
that circle it equals the difference between the trace and the positive part. -/
theorem conic_laurent_split_at_inner {a : ℂ} (ha : a ≠ 0) (ha₁ : ‖a‖ < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1 \ ball 0 ‖a‖))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hout : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ U)
    (hin : ∀ z ∈ sphere (0 : ℂ) ‖a‖, ‖f z‖ ≤ V) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ N (closedBall 0 1) ∧
      N 0 = 0 ∧ (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖P z‖ ≤ 2*U) ∧
      ∀ z : ℂ, ‖a‖ ≤ ‖z‖ → ‖z‖ < 1 → f z = P z+N (a/z) := by
  obtain ⟨P,N,hP,hN,h₀,hb,hfN⟩ := conic_laurent_split ha ha₁ hf hU hV hout hin
  let G (v : ℂ) := f (a/v) - P (a/v)
  let N' (v : ℂ) := if ‖v‖ < 1 then N v else G v
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have he (v : ℂ) (hv : ‖a‖ < ‖v‖) : N' v = G v := by
    by_cases h : ‖v‖ < 1
    · have hpos := ha₀.trans hv
      have h₁ : ‖a‖ < ‖a/v‖ := by
        rw [norm_div,lt_div_iff₀ hpos]
        exact mul_lt_of_lt_one_right ha₀ h
      have h₂ : ‖a/v‖ < 1 := by rw [norm_div]; exact (div_lt_one hpos).mpr hv
      have H := hfN (a/v) h₁ h₂
      rw [show a/(a/v) = v by field_simp] at H
      simp only [N',ite_eq_left h,G,H,add_sub_cancel_left]
    · simp [N',h]
  refine ⟨P,N',hP,?_,by simpa [N'] using h₀,fun z hz ↦ (hb z hz).1,?_⟩
  · intro v hv
    rcases (mem_closedBall_zero_iff.mp hv).lt_or_eq with h|h
    · apply (hN v (mem_ball_zero_iff.mpr h)).congr
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with z hz
      exact (ite_eq_left hz).symm
    · have hv₀ := norm_ne_zero_iff.mp (h ▸ one_ne_zero)
      have hd : AnalyticAt ℂ (fun w : ℂ ↦ a/w) v := analyticAt_const.div analyticAt_id hv₀
      have ht : ‖a/v‖ = ‖a‖ := by rw [norm_div,h,div_one]
      have hfv : a/v ∈ closedBall 0 1 \ ball 0 ‖a‖ :=
        ⟨mem_closedBall_zero_iff.mpr (ht.trans_le ha₁.le),fun h' ↦ (mem_ball_zero_iff.mp h').ne ht⟩
      have hG : AnalyticAt ℂ G v := ((hf _ hfv).comp hd).sub
        ((hP _ (mem_ball_zero_iff.mpr (ht.trans_lt ha₁))).comp hd)
      apply hG.congr
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (h ▸ ha₁ : ‖a‖ < ‖v‖)] with w hw
      exact (he w hw).symm
  · intro z hz h₁
    have hz₀ := norm_pos_iff.mp (ha₀.trans_le hz)
    rcases hz.lt_or_eq with h|h
    · have hv : ‖a/z‖ < 1 := by rw [norm_div]; exact (div_lt_one (ha₀.trans h)).mpr h
      simpa only [N',ite_eq_left hv] using hfN z h h₁
    · have hv : ‖a/z‖ = 1 := by rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hz₀)]
      simp only [N',ite_eq_right (not_lt.mpr hv.ge),G,show a/(a/z) = z by field_simp]
      abel

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
