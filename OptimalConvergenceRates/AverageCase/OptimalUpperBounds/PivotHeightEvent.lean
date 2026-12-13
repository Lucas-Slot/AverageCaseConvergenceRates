import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartHeightIncidence

/-! Passing from one moving center in one pivot to all the pivot charts,
using outer measure throughout. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem pivot_chart_event {n d : ℕ} (R H B : ℝ) (N : ℕ) {J : ℝ} (hJ : 0 ≤ J)
    (hj : law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧ localHeightFails G R H B N} ≤ ENNReal.ofReal J) :
    law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧ ¬chartHeightsBounded G R H B N} ≤
      ENNReal.ofReal (((n:ℝ)+1)*J) := by
  let E : Set (Form (n+1) (2*d)) := {G | G.bwNorm ≤ 2 ∧ localHeightFails G R H B N}
  let T (j : Fin (n+1)) := permutedForm (D := 2*d) (pivotPermutation j)
  have he : {G : Form (n+1) (2*d) | G.bwNorm ≤ 2 ∧ ¬chartHeightsBounded G R H B N} ⊆ ⋃ j, T j ⁻¹' E := by
    rintro G ⟨hG,hn⟩
    by_contra hnone
    apply hn
    intro j x hx
    by_contra hf
    apply hnone (mem_iUnion.mpr ⟨j,?_⟩)
    exact ⟨by simpa [T] using hG,x,hx,hf⟩
  apply (measure_mono he).trans
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc _ ≤ ∑ _j : Fin (n+1), ENNReal.ofReal J := sum_le_sum fun j _ ↦
          ((measurePreserving_permutedForm (pivotPermutation j)).measure_preimage_le E).trans hj
       _ = _ := by
         rw [ENNReal.ofReal_mul (by positivity)]
         simp [nsmul_eq_mul,ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]

theorem pivot_height_incidence {k d : ℕ} (hd : 3 ≤ 2*d) :
    let n := 3+k
    ∃ (L : NNReal) (c B D J : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < D ∧ 0 < J ∧
      ∀ {r : ℝ}, 0 < r → r ≤ (L:ℝ)/2 →
      (∀ G : Form (n+1) (2*d), G.bwNorm ≤ 2 → chartHeightsBounded G (c*r) (D*r^4) B (n+7)) ∧
      law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧ ¬chartHeightsBounded G (c*r) 0 B (n+7)} ≤
        ENNReal.ofReal (J*r^14) ∧
      (∀ a, r ≤ a → a ≤ 1 → law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧
        ¬chartHeightsBounded G (c*r) (D*r^5/a) B (n+7)} ≤ ENNReal.ofReal (J*r^14*a^14)) := by
  intro n
  obtain ⟨L,c,B,D,J,hL,hL₁,hc,hc₁,hB,hD,hJ,H⟩ := chart_height_incidence (k := k) hd
  refine ⟨L,c,B,D,((n:ℝ)+1)*J,hL,hL₁,hc,hc₁,hB,hD,by positivity,?_⟩
  intro r hr hrL
  obtain ⟨hdet,hzero,hshell⟩ := H hr hrL
  refine ⟨?_,?_,?_⟩
  · intro G hG j x hx
    by_contra hh
    exact hdet (permutedForm (pivotPermutation j) G) (by simpa using hG) ⟨x,hx,hh⟩
  · exact (pivot_chart_event _ _ _ _ (by positivity) hzero).trans_eq (congrArg ENNReal.ofReal (by ring))
  · intro a hra ha₁
    have ha := hr.trans_le hra
    exact (pivot_chart_event _ _ _ _ (by positivity) (hshell a hra ha₁)).trans_eq (congrArg ENNReal.ofReal (by ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
