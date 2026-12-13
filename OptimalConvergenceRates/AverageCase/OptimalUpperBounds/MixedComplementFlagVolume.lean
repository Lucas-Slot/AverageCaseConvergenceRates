import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedComplementFlagSlots

/-! The fixed Lebesgue box for the remaining original coordinates on a
dyadic shell. Its bounds are uniform over all sampled residuals and over
the two mixed coordinates that enter the fifth test. -/

noncomputable section

open Set Metric MeasureTheory Finset Function
open scoped ENNReal Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev VerticalFlagComplement (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) :=
  mixedPairComplement hd (softFlagEmbedding h) 1 (packedHardAxis h (middleHardIndex h)) (packedHardAxis_outside _)

def retainedFlagWindow (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) (r l C K : ℝ) : Set (VerticalFlagComplement h hd → ℝ) :=
  rectangularBox (Function.extend (retainedFlagEmbedding hd)
    (fun s ↦ C*jetWidth r l (slotKind (complementFlagSlot h s))) (fun _ ↦ K))

theorem jetWidth_double {r a l : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hl : 0 ≤ l) (hal : a ≤ 2*l) (i : Fin 10) :
    jetWidth r a i ≤ 4*jetWidth r l i := by
  have hh := pow_le_pow_left₀ ha hal 2
  have h₁ := mul_le_mul_of_nonneg_left hal hr
  have h₂ := mul_le_mul_of_nonneg_left hal (sq_nonneg r)
  fin_cases i <;> simp [jetWidth] <;> nlinarith only [hh,h₁,h₂,hr,hl,hal,sq_nonneg r,sq_nonneg l,
    mul_nonneg hr hl,mul_nonneg (sq_nonneg r) hl,pow_nonneg hr 3]

theorem retained_flag_window_volume (h : ℕ) {d : ℕ} (hd : 4 ≤ 2*d) {r l C K : ℝ}
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    volume (retainedFlagWindow h hd r l C K)=
      ENNReal.ofReal ((2*K)^Fintype.card {i // i ∉ range (retainedFlagEmbedding (h := h) hd)}*
        (2*C)^Fintype.card (MixedComplementFlagSlot h)*r^(4+4*h)*l^(10+h)) := by
  let e := retainedFlagEmbedding (h := h) hd
  let w (s : MixedComplementFlagSlot h) := C*jetWidth r l (slotKind (complementFlagSlot h s))
  have hw (s) : 0 ≤ w s := by
    apply mul_nonneg hC
    generalize slotKind (complementFlagSlot h s)=i
    fin_cases i <;> simp [jetWidth] <;> positivity
  have hw' (i) : 0 ≤ Function.extend e w (fun _ ↦ K) i := by
    by_cases he : i ∈ range e
    · obtain ⟨s,rfl⟩ := he
      rw [e.injective.extend_apply]
      exact hw _
    · rwa [Function.extend_apply' _ _ _ he]
  change volume (rectangularBox (Function.extend e w (fun _ ↦ K)))=_
  rw [volume_rectangularBox _ hw',extended_width_product]
  have hp : (∏ s, 2*w s)=(2*C)^Fintype.card (MixedComplementFlagSlot h)*(r^(4+4*h)*l^(10+h)) := by
    simp only [w,←mul_assoc,prod_mul_distrib,prod_const,card_univ,retained_flag_width_product,mul_pow]
  rw [hp]
  congr 1
  ring

theorem sampled_retained_flag_window (h d : ℕ) (hd : 4 ≤ 2*d) (Z : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) (F : Form ((3+h)+1) (2*d)),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → ∀ {r l a C : ℝ}, 0 ≤ r → 0 ≤ l → 0 ≤ a → a ≤ 2*l → 0 ≤ C →
      (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F (derivativeSlotEmbedding (by omega) s)| ≤
        C*jetWidth r a (slotKind s)) →
      let e := softFlagEmbedding h
      let j := middleHardIndex h
      let Y := splitSlopeJetBlocks hd e (projectiveTaylorBlock le_rfl p U F)
      let Z' := splitMixedPair hd e 1 (packedHardAxis h j) (packedHardAxis_outside j) Y.2.2
      Z'.2 ∈ retainedFlagWindow h hd r l (4*C) K := by
  obtain ⟨K,hK,hjet⟩ := movingTaylorBlock_bounded (3+h) d (2*d) Z
  refine ⟨K,hK,?_⟩
  intro p U F hF hp r l a C hr hl ha hal hC hbox e j Y Z'
  have hj := hjet (F,(frameParameters p U).1) (max_le hF ((norm_fst_le _).trans hp))
  rw [movingTaylorBlock_eq (le_refl (2*d))] at hj
  let E := retainedFlagEmbedding (h := h) hd
  let w (s : MixedComplementFlagSlot h) := (4*C)*jetWidth r l (slotKind (complementFlagSlot h s))
  have H (i : VerticalFlagComplement h hd) : |Z'.2 i| ≤ Function.extend E w (fun _ ↦ K) i := by
    by_cases hi : i ∈ range E
    · obtain ⟨s,rfl⟩ := hi
      rw [E.injective.extend_apply]
      let b := complementFlagSlot h s
      let v := fullDerivativeSlot (by omega : 3 ≤ 2*d) b
      change |projectiveTaylorBlock le_rfl p U F v| ≤ w s
      have hh := congrFun (fullProjectiveJet_coordinates F p U) v
      change (fullProjectiveJet p U F).val.coeff (tangentExponent v.val)=_ at hh
      rw [←hh,full_flag_slot_coefficient (by omega : 3 ≤ 2*d) p U F b _ (fullDerivativeSlot_exponent _ b)]
      calc _ ≤ C*jetWidth r a (slotKind b) := hbox b
           _ ≤ C*(4*jetWidth r l (slotKind b)) := mul_le_mul_of_nonneg_left (jetWidth_double hr ha hl hal _) hC
           _ = _ := by dsimp [w,b]; ring
    · rw [Function.extend_apply' _ _ _ hi]
      exact (norm_le_pi_norm (projectiveTaylorBlock le_rfl p U F) _).trans hj
  exact ⟨fun i ↦ (abs_le.mp (H i)).1,fun i ↦ (abs_le.mp (H i)).2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
