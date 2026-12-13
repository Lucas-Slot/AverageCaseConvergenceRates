import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AngularQuarticRoots

/-! A finite selection of quartic neighborhoods with a uniform tolerance for
the negative part of the actual quartic. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_quartic_neighborhoods {K : Set (Fin 5 → ℝ)} (hK : IsCompact K)
    (radius : K → ℝ)
    (hR : ∀ q : K, (∀ x y, 0 ≤ binaryQuarticValue q.val x y) → 0 < radius q) :
    ∃ (F : Finset K) (ε : ℝ), 0 < ε ∧
      ∀ p ∈ K, (∀ x y : ℝ, -ε * max 1 ((|x|+|y|)^4) ≤ binaryQuarticValue p x y) →
        ∃ q ∈ F, (∀ x y, 0 ≤ binaryQuarticValue q.val x y) ∧ ‖p-q.val‖ < radius q := by
  classical
  let Good (q : K) := ∀ x y, 0 ≤ binaryQuarticValue q.val x y
  have localCover (q : K) : ∃ U ∈ 𝓝 q.val, ∃ e > (0 : ℝ), ∀ p ∈ U,
      (∀ x y : ℝ, -e * max 1 ((|x|+|y|)^4) ≤ binaryQuarticValue p x y) →
      Good q ∧ ‖p-q.val‖ < radius q := by
    by_cases h : Good q
    · exact ⟨ball q.val (radius q), ball_mem_nhds _ (hR q h), 1, zero_lt_one,
        fun p hp _ ↦ ⟨h,by simpa only [mem_ball,dist_eq_norm] using hp⟩⟩
    unfold Good at h
    push Not at h
    obtain ⟨x,y,hneg⟩ := h
    let a := binaryQuarticValue q.val x y
    let b := max 1 ((|x|+|y|)^4)
    have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
    have ha : a < 0 := hneg
    have hc : Continuous (fun p : Fin 5 → ℝ ↦ binaryQuarticValue p x y) := by
      unfold binaryQuarticValue
      fun_prop
    have hU := (isOpen_lt hc (continuous_const (y := a/2))).mem_nhds
      (show binaryQuarticValue q.val x y < a/2 by change a < a/2; linarith)
    refine ⟨_,hU,(-a/2)/b,div_pos (div_pos (neg_pos.mpr ha) (by norm_num)) hb,?_⟩
    intro p hp htest
    change binaryQuarticValue p x y < a/2 at hp
    have hh := htest x y
    change -((-a/2)/b)*b ≤ binaryQuarticValue p x y at hh
    rw [neg_mul,div_mul_cancel₀ _ hb.ne'] at hh
    exfalso
    linarith
  choose U hU e he H using localCover
  obtain ⟨F,hF⟩ := hK.elim_nhds_subcover' (fun q hq ↦ U ⟨q,hq⟩) (fun q hq ↦ hU ⟨q,hq⟩)
  let E := insert 1 (F.image e)
  have hE : E.Nonempty := Finset.insert_nonempty ..
  let ε := E.min' hE
  have hε : 0 < ε := by
    have hm := E.min'_mem hE
    rcases Finset.mem_insert.mp hm with h | h
    · simpa only [ε,h] using (zero_lt_one : (0 : ℝ) < 1)
    · obtain ⟨q,_,hq⟩ := Finset.mem_image.mp h
      change 0 < E.min' hE
      rw [← hq]
      exact he q
  refine ⟨F,ε,hε,?_⟩
  intro p hp htest
  obtain ⟨q,hq,hpU⟩ := mem_iUnion₂.mp (hF hp)
  have hεq : ε ≤ e q := E.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem e hq))
  refine ⟨q,hq,H q p hpU (fun x y ↦ ?_)⟩
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hεq) (zero_le_one.trans (le_max_left ..))).trans (htest x y)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
