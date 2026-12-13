import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalDoubledCubicRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFourfoldChoice

/-! A single tolerance works for all bounded real axis jets and all nearby
complex slice coefficients. Doubling the cubic family fixes the representative
on the entire transverse disk. -/

noncomputable section

open Set Metric

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

private theorem doubled_reference_model {ι : Type*} [Fintype ι] {g : FiniteAxisJets ι}
    (h : axisMomentError g=0) :
    1 ≤ ‖leading (doubledData (referenceData g)).2‖ ∧
      cancellationDefect (doubledData (referenceData g))=0 := by
  obtain ⟨h₀,h₁,hw,hv⟩ := jets_of_zero_moment_error h
  have he : referenceData g=(0,![0,0,complexRow (g 2),complexRow (g 3)]) := by
    refine Prod.ext rfl ?_
    funext k i
    fin_cases k <;> simp [referenceData,complexRow,h₀,h₁]
  rw [he]
  exact doubled_model (g 3) (g 2) hw hv

private theorem compact_thresholds {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {d f g : X → ℝ} (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (hzero : ∀ u ∈ K, d u ≤ 0 → 1 ≤ f u ∧ g u=0) :
    ∃ η > 0, ∀ u ∈ K, d u ≤ η → 1/2 ≤ f u ∧ g u ≤ ε := by
  let bad := K ∩ ({u | f u ≤ 1/2} ∪ {u | ε ≤ g u})
  have hb : IsCompact bad := hK.inter_right
    ((isClosed_le hf continuous_const).union (isClosed_le continuous_const hg))
  have hpos (u) (hu : u ∈ bad) : 0 < d u := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := hzero u hu.1 h
    rcases hu.2 with hh | hh
    · change f u ≤ 1/2 at hh
      linarith
    · change ε ≤ g u at hh
      linarith
  obtain ⟨η,hη,hsep⟩ : ∃ η > 0, ∀ u ∈ bad, η < d u := by
    by_cases h : bad.Nonempty
    · obtain ⟨u,hu,hm⟩ := hb.exists_isMinOn h hd.continuousOn
      exact ⟨d u/2, by linarith [hpos u hu],fun w hw ↦ (half_lt_self (hpos u hu)).trans_le (hm hw)⟩
    · exact ⟨1,zero_lt_one,fun u hu ↦ (h ⟨u,hu⟩).elim⟩
  refine ⟨η,hη,fun u hu hdu ↦ ?_⟩
  have hn : u ∉ bad := fun h ↦ not_lt_of_ge hdu (hsep u h)
  exact ⟨le_of_not_gt fun hh ↦ hn ⟨hu,Or.inl hh.le⟩,le_of_not_gt fun hh ↦ hn ⟨hu,Or.inr hh.le⟩⟩

private theorem doubled_near_axis (ι : Type*) [Fintype ι] (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (g : FiniteAxisJets ι) (z : FiniteCoefficients ι), ‖(g,z)‖ ≤ M+1 →
      axisMomentError g+‖z-referenceData g‖ ≤ η →
        1/2 ≤ ‖leading (doubledData z).2‖ ∧ cancellationDefect (doubledData z) ≤ ε := by
  let X := FiniteAxisJets ι × FiniteCoefficients ι
  let f (u : X) := ‖leading (doubledData u.2).2‖
  let g (u : X) := cancellationDefect (doubledData u.2)
  let d (u : X) := axisMomentError u.1+‖u.2-referenceData u.1‖
  have ha : Continuous (doubledData (ι := ι)) := continuous_iff_continuousAt.mpr fun z ↦
    (doubledData_analytic z).continuousAt
  have hl : Continuous (fun z : FiniteCoefficients (ι ⊕ ι) ↦ leading z.2) :=
    continuous_iff_continuousAt.mpr fun z ↦ (leading_analytic z).continuousAt
  have hf : Continuous f := (hl.comp (ha.comp continuous_snd)).norm
  have hg : Continuous g := (cancellationDefect_continuous (ι := ι ⊕ ι)).comp (ha.comp continuous_snd)
  have hd : Continuous d := ((axisMomentError_continuous (ι := ι)).comp continuous_fst).add
    (continuous_snd.sub ((reference_continuous (ι := ι)).comp continuous_fst)).norm
  have hzero (u : X) (_hu : u ∈ closedBall 0 (M+1)) (h : d u ≤ 0) : 1 ≤ f u ∧ g u=0 := by
    change axisMomentError u.1+‖u.2-referenceData u.1‖ ≤ 0 at h
    have H₀ : 0 ≤ axisMomentError u.1 := norm_nonneg _
    have H₁ := norm_nonneg (u.2-referenceData u.1)
    have hmoment : axisMomentError u.1=0 := by linarith only [h,H₀,H₁]
    have he : u.2=referenceData u.1 := sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [h,H₀,H₁]))
    change 1 ≤ ‖leading (doubledData u.2).2‖ ∧ cancellationDefect (doubledData u.2)=0
    rw [he]
    exact doubled_reference_model hmoment
  obtain ⟨η,hη,H⟩ := compact_thresholds (isCompact_closedBall (0 : X) (M+1)) hd hf hg hε hzero
  exact ⟨η,hη,fun g z hgz hsmall ↦ H (g,z) (mem_closedBall_zero_iff.mpr hgz) hsmall⟩

/-- Bounded axis jets with small moment error and small coefficient displacement
give a uniform lower bound on the leading row and any prescribed defect tolerance. -/
theorem uniform_doubled_rows (ι : Type*) [Fintype ι] {M : ℝ} (hM : 0 ≤ M) :
    ∃ L > 0, ∀ {ε : ℝ}, 0 < ε → ∃ η > 0, η ≤ 1 ∧ ∀ g : FiniteAxisJets ι, ‖g‖ ≤ M →
      ∀ z : FiniteCoefficients ι, axisMomentError g+‖z-referenceData g‖ ≤ η →
        ‖doubledData z‖ ≤ L ∧ 1/2 ≤ ‖leading (doubledData z).2‖ ∧ cancellationDefect (doubledData z) ≤ ε := by
  let F := doubledData (ι := ι)
  have ha : Continuous F := continuous_iff_continuousAt.mpr fun z ↦ (doubledData_analytic z).continuousAt
  have hA := isCompact_closedBall (0 : FiniteCoefficients ι) (M+1)
  obtain ⟨L,hL⟩ := hA.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro ε hε
  obtain ⟨η,hη,H⟩ := doubled_near_axis ι M hε
  refine ⟨min 1 η,lt_min zero_lt_one hη,min_le_left ..,?_⟩
  intro g hg z hz
  have hnorm := norm_sub_le_norm_sub_add_norm_sub z (referenceData g) 0
  simp only [sub_zero] at hnorm
  have hnon : 0 ≤ axisMomentError g := norm_nonneg _
  have hzn : ‖z‖ ≤ M+1 := by linarith only [hnorm,hg,referenceData_norm g,hnon,hz,min_le_left 1 η]
  have hpair : ‖(g,z)‖ ≤ M+1 := max_le (by linarith only [hg]) hzn
  exact ⟨(hL z (mem_closedBall_zero_iff.mpr hzn)).trans (le_max_right ..),
    H g z hpair (hz.trans (min_le_right ..))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
