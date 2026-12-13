import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleExtension
import Mathlib.Order.Interval.Set.Infinite

/-! A nonzero analytic trace has zero-free reciprocal boundary circles at
some radius in any prescribed interval. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_reciprocal_radius_choice {r L U : ℝ} (hr : 0 < r) (hL : 1 ≤ L)
    (hLU : L < U) (hUr : U < r⁻¹) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹)) {w : ℂ} (hw : ‖w‖=1) (hne : f w ≠ 0) :
    ∃ t ∈ Ioo L U, ∃ δ > 0, ∀ z : ℂ, ‖z‖=t ∨ ‖z‖=t⁻¹ → δ ≤ ‖f z‖ := by
  classical
  have hU₁ := hL.trans_lt hLU
  have hU₀ := zero_lt_one.trans hU₁
  have hUi := inv_le_one_of_one_le₀ hU₁.le
  have hrU : r < U⁻¹ := by simpa using (inv_lt_inv₀ (inv_pos.mpr hr) hU₀).mpr hUr
  let K := closedAnnulus U⁻¹ U
  have hK : K ⊆ openAnnulus r r⁻¹ := fun z hz ↦ ⟨hrU.trans_le hz.1,hz.2.trans_lt hUr⟩
  have hwK : w ∈ K := ⟨hw ▸ hUi,hw ▸ hU₁.le⟩
  let Z := {z ∈ K | f z=0}
  have hZ : Z.Finite := finite_zeros_closedAnnulus (inv_nonneg.mpr hU₀.le) (hUi.trans hU₁.le)
    (hf.mono hK) hwK hne
  obtain ⟨t,ht,havoid⟩ := (Set.Ioo_infinite hLU).exists_notMem_finite
    ((hZ.image norm).union (hZ.image (fun z : ℂ ↦ ‖z‖⁻¹)))
  have ht₁ := hL.trans_lt ht.1
  have ht₀ := zero_lt_one.trans ht₁
  have hti := inv_le_one_of_one_le₀ ht₁.le
  have hbd (z : ℂ) (hz : ‖z‖=t ∨ ‖z‖=t⁻¹) : z ∈ K := by
    rcases hz with h|h
    · exact ⟨h ▸ hUi.trans ht₁.le,h ▸ ht.2.le⟩
    · exact ⟨h ▸ (inv_le_inv₀ hU₀ ht₀).mpr ht.2.le,h ▸ hti.trans hU₁.le⟩
  have hn (z : ℂ) (hz : ‖z‖=t ∨ ‖z‖=t⁻¹) (hzero : f z=0) : False := by
    apply havoid
    have H : z ∈ Z := ⟨hbd _ hz,hzero⟩
    rcases hz with hh|hh
    · exact Or.inl ⟨z,H,hh⟩
    · exact Or.inr ⟨z,H,by simp [hh]⟩
  let S := sphere (0:ℂ) t ∪ sphere 0 t⁻¹
  have hs (z : ℂ) : z ∈ S ↔ ‖z‖=t ∨ ‖z‖=t⁻¹ := by simp [S,mem_sphere]
  have hw₀ : (t:ℂ) ∈ S := (hs _).mpr (Or.inl (by simp [abs_of_pos ht₀]))
  obtain ⟨z,hz,hm⟩ := ((isCompact_sphere _ _).union (isCompact_sphere _ _)).exists_isMinOn
    (show S.Nonempty from ⟨(t:ℂ),hw₀⟩)
    ((hf.mono (fun p hp ↦ hK (hbd p ((hs p).mp hp)))).continuousOn.norm)
  exact ⟨t,ht,‖f z‖,norm_pos_iff.mpr (hn z ((hs z).mp hz)),fun y hy ↦ hm ((hs y).mpr hy)⟩

/-- An arbitrary nonnegative trace admits a product with its reciprocal
reflection, including at the zeros on the unit circle. -/
theorem elliptic_reciprocal_trace_factor {r : ℝ} (hr : 0 < r) (hr₄ : r < 1/4)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hn : ∀ z : ℂ, ‖z‖=1 → 0 ≤ f z) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus r r⁻¹) ∧
      ∀ z ∈ openAnnulus r r⁻¹, H z*ellipticCircleReflect H z = f z := by
  classical
  have hr₁ : r<1 := by linarith
  have hR₁ := (one_lt_inv₀ hr).mpr hr₁
  let A := openAnnulus r r⁻¹
  have hu (z : ℂ) (hz : ‖z‖=1) : z ∈ A := ⟨hz ▸ hr₁,hz ▸ hR₁⟩
  by_cases h : ∀ z : ℂ, ‖z‖=1 → f z=0
  · have H := elliptic_circle_unique (isConnected_openAnnulus hr.le (hr₁.trans hR₁)).isPreconnected
      (hu 1 norm_one) hf (g:=fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) (fun z hz ↦ h z hz)
    exact ⟨fun _ ↦ 0,fun _ _ ↦ analyticAt_const,fun z hz ↦ (zero_mul _).trans (H hz).symm⟩
  push_neg at h
  obtain ⟨w,hw,hne⟩ := h
  have hbig : (3:ℝ) < r⁻¹ := by rw [←one_div,lt_div_iff₀ hr]; linarith only [hr₄]
  obtain ⟨t,ht,δ,hδ,hd⟩ := elliptic_reciprocal_radius_choice hr (by norm_num : (1:ℝ)≤2)
    (by norm_num : (2:ℝ)<3) hbig hf hw hne
  have ht₀ : 0 < t := by linarith only [ht.1]
  have hti : t⁻¹ < 1 := (inv_lt_one₀ ht₀).mpr (by linarith only [ht.1])
  have hs : 1/4 ≤ t⁻¹ := by rw [←one_div,le_div_iff₀ ht₀]; linarith only [ht.2]
  let K := closedAnnulus t⁻¹ t
  have inc : K ⊆ A := fun _ hz ↦ ⟨(hr₄.trans_le hs).trans_le hz.1,hz.2.trans_lt (ht.2.trans hbig)⟩
  have hfin := finite_zeros_closedAnnulus (inv_nonneg.mpr ht₀.le)
    (by linarith only [hti,ht.1] : t⁻¹ ≤ t) (hf.mono inc) (show w ∈ K from ⟨hw ▸ hti.le,hw ▸ (by linarith only [ht.1])⟩) hne
  let T := hfin.toFinset
  obtain ⟨G,hG,hG₀,hGb,_⟩ := elliptic_circle_bounded_factor hr (hr₄.trans_le hs) hs hti hδ hf hn
    (fun z hz ↦ hd z (by simpa only [inv_inv,or_comm] using hz)) T
    (fun z hz ↦ by simpa only [inv_inv] using (hfin.mem_toFinset.mp hz).1)
    (fun z hz h ↦ hfin.mem_toFinset.mpr ⟨by simpa only [inv_inv] using hz,h⟩) le_rfl
  exact ⟨_,elliptic_circle_extension hr hr₁ hf hG hG₀ hn hGb⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
