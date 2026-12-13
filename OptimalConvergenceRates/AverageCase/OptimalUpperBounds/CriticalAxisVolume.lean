import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticCriticalAxes

/-! Counting the actual angular axes at fixed measured quartic. The reference
axes used to construct the vertex can vary between forms. The number of
possible one-well tests is at most ten and the number of ordered pairs at
most one hundred. These constants do not depend on the strip widths. -/

noncomputable section
open Set Metric Matrix Finset MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def quarticSlice (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (q : Fin 5 → ℝ) :=
  (fun w : (Fin 2 → ℝ) × (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ (w.1,w.2.2,w.2.1,q)) ⁻¹' E

private theorem quarticSlice_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (q : Fin 5 → ℝ) :
    volume (quarticSlice E q) =
      ∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) := by
  have hm : MeasurableSet (quarticSlice E q) := hE.preimage (by fun_prop)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  apply lintegral_congr
  intro z
  exact Measure.prod_apply (measurable_prodMk_left hm)

private theorem finite_quartic_sections {ι : Type*} (I : Finset ι) (q : Fin 5 → ℝ)
    (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (D : ι → Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hm : ∀ i, MeasurableSet (D i))
    (hcover : ∀ z u c, (z,u,c,q) ∈ E → ∃ i ∈ I, (z,u,c,q) ∈ D i) {K : ℝ≥0∞}
    (hcost : ∀ i ∈ I, (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ,
      volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' D i)) ≤ K) :
    (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E)) ≤ I.card*K := by
  rw [← quarticSlice_volume E hE]
  have hsub : quarticSlice E q ⊆ ⋃ i ∈ I, quarticSlice (D i) q := by
    rintro ⟨z,c,u⟩ h
    obtain ⟨i,hi,hu⟩ := hcover z u c h
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hu⟩⟩
  apply (measure_mono hsub).trans
  apply (measure_biUnion_finset_le I _).trans
  calc _ ≤ ∑ _i ∈ I, K := sum_le_sum fun i hi ↦ (quarticSlice_volume _ (hm i) q).le.trans (hcost i hi)
       _ = _ := by simp [nsmul_eq_mul]

theorem critical_one_well_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (Q : Set (Fin 5 → ℝ)) (hQ : MeasurableSet Q) {P δ a b : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (B : ℝ≥0∞)
    (hquartic : ∀ z u c q, (z,u,c,q) ∈ E → q ∈ Q)
    (hquad : ∀ q ∈ Q, ∀ z c, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) ≤ B)
    (hrows : ∀ z u c q, (z,u,c,q) ∈ E → quarticSlopePoly q ≠ 0 ∧
      ∃ v : Fin 2 → ℝ, v 0^2+v 1^2=1 ∧ quarticAngularDerivative q (v 0) (v 1) = 0 ∧
        z ∈ vertexStrip P δ (v 0) (v 1) ∧ (cubicHermiteMatrix (v 0) (v 1) (-v 1) (v 0)).mulVec c ∈
          rectangularBox ![a,δ,b,b]) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) ≤
      (10*(B*ENNReal.ofReal (128*P*a*b^2*δ^2)))*volume Q := by
  classical
  apply centered_volume_of_sections E hE Q hQ _ hquartic
  intro q hq
  let I := (quarticCriticalAxes q).filter (fun v ↦ v 0^2+v 1^2=1)
  let D (v : Fin 2 → ℝ) : Set ((Fin 2 → ℝ) × BinaryJetBlocks) := E ∩
    {w | w.1 ∈ vertexStrip P δ (v 0) (v 1) ∧
      (cubicHermiteMatrix (v 0) (v 1) (-v 1) (v 0)).mulVec w.2.2.1 ∈ rectangularBox ![a,δ,b,b]}
  have hm (v) : MeasurableSet (D v) := hE.inter (((measurableSet_vertexStrip ..).preimage measurable_fst).inter
    (measurableSet_Icc.preimage (((cubicHermiteMatrix (v 0) (v 1) (-v 1) (v 0)).toLin'.continuous_of_finiteDimensional.measurable).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have hcover (z u c) (h : (z,u,c,q) ∈ E) : ∃ v ∈ I, (z,u,c,q) ∈ D v := by
    obtain ⟨hp, v, hv, hc, hz, hh⟩ := hrows z u c q h
    exact ⟨v, mem_filter.mpr ⟨mem_quarticCriticalAxes hp hv hc,hv⟩, h, hz, hh⟩
  have H := finite_quartic_sections I q E hE D hm hcover (fun v hv ↦
    one_well_vertex_window (D v) q (mem_filter.mp hv).2 hP hδ ha hb B
      (fun z c ↦ (measure_mono (preimage_mono inter_subset_left)).trans (hquad q hq z c)) (fun _ _ _ h ↦ h.2))
  apply H.trans (mul_le_mul_of_nonneg_right _ bot_le)
  exact_mod_cast (card_filter_le _ _).trans (quarticCriticalAxes_card q)

theorem critical_two_well_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (Q : Set (Fin 5 → ℝ)) (hQ : MeasurableSet Q) {P δ a b s : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (B : ℝ≥0∞)
    (hquartic : ∀ z u c q, (z,u,c,q) ∈ E → q ∈ Q)
    (hcenter : ∀ z u c q, (z,u,c,q) ∈ E → ‖z‖ ≤ P)
    (hquad : ∀ q ∈ Q, ∀ z c, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) ≤ B)
    (hrows : ∀ z u c q, (z,u,c,q) ∈ E → quarticSlopePoly q ≠ 0 ∧
      ∃ v w : Fin 2 → ℝ, v 0^2+v 1^2=1 ∧ w 0^2+w 1^2=1 ∧ s ≤ |vertexDet v w| ∧
        quarticAngularDerivative q (v 0) (v 1) = 0 ∧ quarticAngularDerivative q (w 0) (w 1) = 0 ∧
        (cubicHermiteMatrix (v 0) (v 1) (w 0) (w 1)).mulVec c ∈ rectangularBox ![a,δ,b,δ]) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) ≤
      (100*(B*ENNReal.ofReal (16*a*b/s^4*δ^2)*ENNReal.ofReal ((2*P)^2)))*volume Q := by
  classical
  apply centered_volume_of_sections E hE Q hQ _ hquartic
  intro q hq
  let Z := quarticCriticalAxes q
  let I := (Z ×ˢ Z).filter (fun v ↦ v.1 0^2+v.1 1^2=1 ∧ v.2 0^2+v.2 1^2=1 ∧ s ≤ |vertexDet v.1 v.2|)
  let D (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Set ((Fin 2 → ℝ) × BinaryJetBlocks) := E ∩
    {z | (cubicHermiteMatrix (v.1 0) (v.1 1) (v.2 0) (v.2 1)).mulVec z.2.2.1 ∈ rectangularBox ![a,δ,b,δ]}
  have hm (v) : MeasurableSet (D v) := hE.inter (measurableSet_Icc.preimage
    (((cubicHermiteMatrix (v.1 0) (v.1 1) (v.2 0) (v.2 1)).toLin'.continuous_of_finiteDimensional.measurable).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hcover (z u c) (h : (z,u,c,q) ∈ E) : ∃ v ∈ I, (z,u,c,q) ∈ D v := by
    obtain ⟨hp, v, w, hv, hw, hdet, hc, hc', hh⟩ := hrows z u c q h
    exact ⟨(v,w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_quarticCriticalAxes hp hv hc,
      mem_quarticCriticalAxes hp hw hc'⟩, hv, hw, hdet⟩, h, hh⟩
  have H := finite_quartic_sections I q E hE D hm hcover (fun v hv ↦
    two_well_vertex_window (D v) q hP hδ hs ha hb (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2.1
      (mem_filter.mp hv).2.2.2 B (fun z j c h ↦ hcenter z j c q h.1)
      (fun z c ↦ (measure_mono (preimage_mono inter_subset_left)).trans (hquad q hq z c)) (fun _ _ _ h ↦ h.2))
  apply H.trans (mul_le_mul_of_nonneg_right _ bot_le)
  have hc : I.card ≤ 100 := by
    apply (card_filter_le _ _).trans
    rw [card_product]
    exact Nat.mul_le_mul (quarticCriticalAxes_card q) (quarticCriticalAxes_card q)
  exact_mod_cast hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
