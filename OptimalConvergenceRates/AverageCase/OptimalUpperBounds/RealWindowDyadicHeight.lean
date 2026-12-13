import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowCost

/-! Enlargement of the signed real-well observations to a common shell scale. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ShallowOutputWindows.enlarge {q : BinaryJetBlocks} {g u : Fin 2 → ℝ}
    {D D' B B' τ τ' : ℝ} (h : ShallowOutputWindows q g u D B τ)
    (hD : D ≤ D') (hB : 0 ≤ B) (hBB : B ≤ B') (hτ : 0 ≤ τ) (hττ : τ ≤ τ') :
    ShallowOutputWindows q g u D' B' τ' := by
  have h₂ : B * τ ^ 2 ≤ B' * τ' ^ 2 := by gcongr; linarith
  have h₁ : (B + 1) * τ ≤ (B' + 1) * τ' := by gcongr; linarith
  obtain ⟨hn, hm, hp⟩ := (transverse_hessian_window_iff ..).mp h.quadratic
  exact ⟨h.quartic_bound.trans hD, h.unit, h.nonradial, h.stationary,
    h.depth.trans h₂, h.pure_cubic.trans h₂, (transverse_hessian_window_iff ..).mpr
      ⟨hn.trans hD, hm.trans h₁, hp.trans h₂⟩, h.weak_slope.trans h₂,
    h.normal_slope.trans h₁⟩

private theorem cubic_window_subset (u v : Fin 2 → ℝ) {a b c d a' b' c' d' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    realCubicWindow u v a b c d ⊆ realCubicWindow u v a' b' c' d' := by
  have hw (i : Fin 4) : (![a,b,c,d] : Fin 4 → ℝ) i ≤ (![a',b',c',d'] : Fin 4 → ℝ) i := by
    fin_cases i <;> assumption
  exact Set.preimage_mono (Set.Icc_subset_Icc (fun i ↦ neg_le_neg (hw i)) hw)

theorem realVertexWindow_enlarge (two : Bool) {q : Fin 5 → ℝ} {z : RealWellSlice}
    {u : Fin 2 → ℝ} {D D' B B' P P' τ τ' ξ ξ' s s' : ℝ}
    (h : realVertexWindow two q z u D B P τ ξ s) (hD : D ≤ D') (hB : 0 ≤ B)
    (hBB : B ≤ B') (hP : P ≤ P') (hτ : 0 ≤ τ) (hττ : τ ≤ τ')
    (hξ : ξ ≤ ξ') (hs : s' ≤ s) : realVertexWindow two q z u D' B' P' τ' ξ' s' := by
  have h₂ : B * τ ^ 2 ≤ B' * τ' ^ 2 := by gcongr; linarith
  cases two with
  | false =>
    obtain ⟨⟨hp, ht⟩, hc⟩ := h
    exact ⟨⟨hp.trans hP, ht.trans hξ⟩, cubic_window_subset _ _ h₂ hξ hD hD hc⟩
  | true =>
    obtain ⟨v, hv, hq, hvu, hp, hc⟩ := h
    exact ⟨v, hv, hq, hs.trans hvu, hp.trans hP, cubic_window_subset _ _ h₂ hξ hD hξ hc⟩

/-- Enlarging the regularization scale increases the reciprocal height even at its kink. -/
theorem real_well_weight_mono {K K' τ τ' m : ℝ} (hK : 0 ≤ K) (hKK : K ≤ K')
    (hτ : 0 < τ) (hττ : τ ≤ τ') :
    K * τ ^ 3 / max τ m ≤ K' * τ' ^ 3 / max τ' m := by
  have hK' := hK.trans hKK
  have ht := hτ.trans_le hττ
  have hfrac : τ / max τ m ≤ τ' / max τ' m := by
    by_cases hm : m ≤ τ'
    · rw [max_eq_left hm, div_self ht.ne']
      exact (div_le_one (hτ.trans_le (le_max_left _ _))).mpr (le_max_left _ _)
    · rw [max_eq_right (hττ.trans (le_of_not_ge hm)), max_eq_right (le_of_not_ge hm)]
      exact div_le_div_of_nonneg_right hττ (ht.le.trans (le_of_not_ge hm))
  calc
    _ = K * τ ^ 2 * (τ / max τ m) := by ring
    _ ≤ K' * τ' ^ 2 * (τ' / max τ' m) := by gcongr
    _ = _ := by ring

/-- The measured height is stable under simultaneous enlargement of its real, Hermite,
fifth-order and angular tests. The transverse minimum and signed direction stay fixed. -/
theorem mixedRealWellHeight_enlarge {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (j e H l B₀ R : ℝ)
    {ε ε' η η' D D' B B' P P' K K' τ τ' ξ ξ' s s' : ℝ}
    {Y Y' : Set (VerticalFlagComplement h hd → ℝ)}
    (hε : ε ≤ ε') (hη : η' ≤ η) (hD : D ≤ D') (hB : 0 ≤ B) (hBB : B ≤ B')
    (hP : P ≤ P') (hK : 0 ≤ K) (hKK : K ≤ K') (hτ : 0 < τ) (hττ : τ ≤ τ')
    (hξ : ξ ≤ ξ') (hs : s' ≤ s) (hY : Y ⊆ Y') (x : MixedWellOutput h hd) :
    mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ ξ s Y x ≤
      mixedRealWellHeight hd two denom j e H l B₀ ε' η' D' B' P' K' R τ' ξ' s' Y' x := by
  classical
  rcases x with ⟨b, q, z, m⟩
  apply Finset.sup_le
  intro u _
  dsimp only
  split_ifs with htest
  · obtain ⟨hw, hv, hb, hh, hq, hm₁, hm₂, hm₃⟩ := htest
    exact (ENNReal.ofReal_le_ofReal (real_well_weight_mono hK hKK hτ hττ)).trans
      (mixedRealWellHeight_of_direction hd two denom (hY hb) hh (hη.trans hq)
        (hw.enlarge hD hB hBB hτ.le hττ)
        (realVertexWindow_enlarge two hv hD hB hBB hP hτ.le hττ hξ hs)
        ⟨hm₁, hm₂, hm₃.trans hε⟩)
  · exact bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
