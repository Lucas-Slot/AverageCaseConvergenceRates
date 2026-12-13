import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticCriticalAxes

/-! # Measurability of tests at the critical axes of a varying quartic

The roots of the angular derivative can meet or disappear as the quartic varies.
On each closed rational interval the least root, with the right endpoint as fallback,
is measurable. These intervals isolate every distinct real root of a nonzero polynomial.
The resulting countable parametrization gives measurable maxima over the finite axis sets. -/

noncomputable section

open Set Metric MeasureTheory Polynomial
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def slopeRootsOn (q : Fin 5 → ℝ) (a b : ℝ) : Set ℝ :=
  Icc a b ∩ {t | angularQuarticSlope q t = 0}

private theorem slopeRootsOn_compact (q : Fin 5 → ℝ) (a b : ℝ) :
    IsCompact (slopeRootsOn q a b) :=
  isCompact_Icc.inter_right (isClosed_eq (by unfold angularQuarticSlope; fun_prop) continuous_const)

private theorem slopeRootsOn_hit_closed (a b : ℝ) :
    IsClosed {q : Fin 5 → ℝ | (slopeRootsOn q a b).Nonempty} := by
  let T := Icc a b
  let graph := {x : (Fin 5 → ℝ) × T | angularQuarticSlope x.1 x.2 = 0}
  have hgraph : IsClosed graph := isClosed_eq (by unfold angularQuarticSlope; fun_prop)
    continuous_const
  have he : Prod.fst '' graph = {q | (slopeRootsOn q a b).Nonempty} := by
    ext q
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨t, t.property, ht⟩
    · rintro ⟨t, ht, hz⟩
      exact ⟨(q, ⟨t, ht⟩), hz, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hgraph

private def leastSlope (a b : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  sInf (insert b (slopeRootsOn q a b))

private theorem leastSlope_spec (a b : ℝ) (q : Fin 5 → ℝ) :
    IsLeast (insert b (slopeRootsOn q a b)) (leastSlope a b q) := by
  obtain ⟨t, ht⟩ := ((slopeRootsOn_compact q a b).insert b).exists_isLeast
    (insert_nonempty b _)
  rwa [leastSlope, ht.csInf_eq]

private theorem leastSlope_measurable (a b : ℝ) : Measurable (leastSlope a b) := by
  apply measurable_of_Iic
  intro t
  by_cases hb : b ≤ t
  · have he : leastSlope a b ⁻¹' Iic t = univ :=
      eq_univ_of_forall (fun q ↦ ((leastSlope_spec a b q).2 (mem_insert ..)).trans hb)
    rw [he]
    exact MeasurableSet.univ
  · have ht : t < b := lt_of_not_ge hb
    have he : leastSlope a b ⁻¹' Iic t = {q | (slopeRootsOn q a t).Nonempty} := by
      ext q
      obtain ⟨hm, hmin⟩ := leastSlope_spec a b q
      constructor
      · intro h
        change leastSlope a b q ≤ t at h
        obtain h' | h' := mem_insert_iff.mp hm
        · exact (hb (h' ▸ h)).elim
        · exact ⟨_, ⟨h'.1.1, h⟩, h'.2⟩
      · rintro ⟨z, ⟨haz, hzt⟩, hz⟩
        exact (hmin (mem_insert_of_mem _ ⟨⟨haz, hzt.trans ht.le⟩, hz⟩)).trans hzt
    rw [he]
    exact (slopeRootsOn_hit_closed a t).measurableSet

theorem measurableSet_quarticSlopePoly_ne_zero :
    MeasurableSet {q : Fin 5 → ℝ | quarticSlopePoly q ≠ 0} := by
  have he : {q : Fin 5 → ℝ | quarticSlopePoly q = 0} =
      ⋂ t : ℝ, {q | angularQuarticSlope q t = 0} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h t
      rw [← quarticSlopePoly_eval, h, eval_zero]
    · intro h
      exact Polynomial.funext fun t ↦ by rw [quarticSlopePoly_eval, h, eval_zero]
  have hc : IsClosed {q : Fin 5 → ℝ | quarticSlopePoly q = 0} := by
    rw [he]
    exact isClosed_iInter (fun t ↦ isClosed_eq (by unfold angularQuarticSlope; fun_prop)
      continuous_const)
  exact hc.isOpen_compl.measurableSet

private theorem isolateSlope {q : Fin 5 → ℝ} {t : ℝ} (ht : t ∈ (quarticSlopePoly q).roots) :
    ∃ a b : ℚ, leastSlope a b q = t := by
  let Z := (quarticSlopePoly q).roots.toFinset
  have htZ : t ∈ Z := Multiset.mem_toFinset.mpr ht
  obtain ⟨ε, hε, hball⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete
    Z.finite_toSet.isDiscrete htZ
  obtain ⟨a, ha₀, ha⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨b, hb, hb₁⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  obtain ⟨hp, hz⟩ := Polynomial.mem_roots'.mp ht
  have hroot : angularQuarticSlope q t = 0 := (quarticSlopePoly_eval q t).symm.trans hz
  obtain ⟨hm, hmin⟩ := leastSlope_spec a b q
  have hle := hmin (mem_insert_of_mem _ (show t ∈ slopeRootsOn q a b from ⟨⟨ha.le, hb.le⟩, hroot⟩))
  refine ⟨a, b, ?_⟩
  rcases mem_insert_iff.mp hm with hm | hm
  · exact (hb.not_ge (hm ▸ hle)).elim
  · have h₁ : leastSlope a b q ∈ ball t ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨ha₀.trans_le hm.1.1, hm.1.2.trans_lt hb₁⟩
    have h₂ : leastSlope a b q ∈ Z := Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr
      ⟨hp, (quarticSlopePoly_eval ..).trans hm.2⟩)
    have hmem : leastSlope a b q ∈ ball t ε ∩ (Z : Set ℝ) := ⟨h₁, h₂⟩
    simpa only [hball, mem_singleton_iff] using hmem

private abbrev AxisIndex := Bool ⊕ (ℚ × ℚ × Bool)

private def verticalAxis (neg : Bool) : Fin 2 → ℝ := if neg then ![0,-1] else ![0,1]

open Classical in
private def axisAt : AxisIndex → (Fin 5 → ℝ) → Fin 2 → ℝ
  | .inl sign, _ => verticalAxis sign
  | .inr (a, b, sign), q =>
    let t := leastSlope a b q
    if quarticSlopePoly q ≠ 0 ∧ angularQuarticSlope q t = 0 then
      if sign then -wellAxis ![1,0] t else wellAxis ![1,0] t
    else verticalAxis sign

private theorem axisAt_measurable (i : AxisIndex) : Measurable (axisAt i) := by
  rcases i with sign | ⟨a, b, sign⟩
  · exact measurable_const
  · have ht := leastSlope_measurable a b
    have hz : MeasurableSet {q | angularQuarticSlope q (leastSlope a b q) = 0} := by
      apply measurableSet_eq_fun _ measurable_const
      unfold angularQuarticSlope
      fun_prop
    have hw : Measurable (fun q ↦ wellAxis ![1,0] (leastSlope a b q)) := by
      unfold wellAxis
      fun_prop
    cases sign
    · exact Measurable.ite (measurableSet_quarticSlopePoly_ne_zero.inter hz) hw measurable_const
    · exact Measurable.ite (measurableSet_quarticSlopePoly_ne_zero.inter hz) hw.neg measurable_const

private theorem range_axisAt (q : Fin 5 → ℝ) :
    range (fun i ↦ axisAt i q) = (quarticCriticalAxes q : Set (Fin 2 → ℝ)) := by
  let Z := (quarticSlopePoly q).roots.toFinset
  let v : Fin 2 → ℝ := ![1,0]
  have hver (s : Bool) : verticalAxis s ∈ quarticCriticalAxes q := by
    cases s <;> simp [verticalAxis, quarticCriticalAxes]
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    rcases i with s | ⟨a, b, s⟩
    · exact hver s
    · dsimp only [axisAt]
      split
      · rename_i h
        have hZ : leastSlope a b q ∈ Z := Multiset.mem_toFinset.mpr
          (Polynomial.mem_roots'.mpr ⟨h.1, (quarticSlopePoly_eval ..).trans h.2⟩)
        cases s
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hZ))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hZ))
      · exact hver s
  · intro hu
    change u ∈ {![0,1], ![0,-1]} ∪ (Z.image (wellAxis v) ∪ Z.image (fun t ↦ -wellAxis v t)) at hu
    rcases Finset.mem_union.mp hu with hv | hs
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨.inl false, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hv
        exact ⟨.inl true, rfl⟩
    · have haxis (t : ℝ) (ht : t ∈ Z) (s : Bool) :
          (if s then -wellAxis v t else wellAxis v t) ∈ range (fun i ↦ axisAt i q) := by
        have hroot := Multiset.mem_toFinset.mp ht
        obtain ⟨a, b, hab⟩ := isolateSlope hroot
        obtain ⟨hp, hz⟩ := Polynomial.mem_roots'.mp hroot
        refine ⟨.inr (a, b, s), ?_⟩
        have htest : quarticSlopePoly q ≠ 0 ∧ angularQuarticSlope q t = 0 :=
          ⟨hp, (quarticSlopePoly_eval q t).symm.trans hz⟩
        simp only [axisAt, hab, ite_eq_left htest, v]
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        exact haxis t ht false
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        exact haxis t ht true

/-- A Borel height can be maximized over the actual critical axes of a varying quartic. -/
theorem measurable_quarticAxes_sup {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → Fin 5 → ℝ}
    (hQ : Measurable Q) {H : Ω × (Fin 2 → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun x ↦ (quarticCriticalAxes (Q x)).sup (fun u ↦ H (x, u))) := by
  have he (x : Ω) : (quarticCriticalAxes (Q x)).sup (fun u ↦ H (x, u)) =
      ⨆ i : AxisIndex, H (x, axisAt i (Q x)) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      obtain ⟨i, rfl⟩ := (range_axisAt (Q x)).symm ▸
        (show u ∈ (quarticCriticalAxes (Q x) : Set (Fin 2 → ℝ)) from hu)
      exact le_iSup_of_le i le_rfl
    · apply iSup_le
      intro i
      apply Finset.le_sup (f := fun u ↦ H (x, u)) (b := axisAt i (Q x))
      change axisAt i (Q x) ∈ (quarticCriticalAxes (Q x) : Set (Fin 2 → ℝ))
      rw [← range_axisAt]
      exact mem_range_self i
  simp_rw [he]
  exact Measurable.iSup fun i ↦ hH.comp (measurable_id.prodMk ((axisAt_measurable i).comp hQ))

/-- Borel tests may also quantify over a second axis of the same measured quartic. -/
theorem measurableSet_exists_quarticAxis {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → Fin 5 → ℝ}
    (hQ : Measurable Q) {S : Set (Ω × (Fin 2 → ℝ))} (hS : MeasurableSet S) :
    MeasurableSet {x | ∃ u ∈ quarticCriticalAxes (Q x), (x, u) ∈ S} := by
  have he : {x | ∃ u ∈ quarticCriticalAxes (Q x), (x, u) ∈ S} =
      ⋃ i : AxisIndex, (fun x ↦ (x, axisAt i (Q x))) ⁻¹' S := by
    ext x
    change (∃ u ∈ (quarticCriticalAxes (Q x) : Set (Fin 2 → ℝ)), (x, u) ∈ S) ↔ _
    rw [← range_axisAt, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨i, rfl⟩, h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦
    hS.preimage (measurable_id.prodMk ((axisAt_measurable i).comp hQ))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
