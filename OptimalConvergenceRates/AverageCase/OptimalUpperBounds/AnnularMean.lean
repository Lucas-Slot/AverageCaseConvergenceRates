import OptimalConvergenceRates.AverageCase.GapRadialTransfer
import OptimalConvergenceRates.AverageCase.FullDegreeMeans
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ResolutionChoice

/-! Conversion of annular hierarchy estimates to Gaussian means at root and full degree. -/

noncomputable section

open MeasureTheory Filter
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open Kostlan OptimalBounds

/-- An upper estimate on the unconditioned annular integral transfers to both means,
with only a fixed dimension- and degree-dependent multiplier. -/
theorem means_upper_of_annular {n D : ℕ} (hn : 3 ≤ n) {C : ℝ} (hC : 0 < C) (L : ℕ)
    (h : ∀ᶠ s in atTop, annularMeanGap n D s ≤ C*(orderLog s)^L / ((s:ℝ)+1)^32) :
    ∃ B : ℝ, 0 < B ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ B*(orderLog s)^L / ((s:ℝ)+1)^32 ∧
      normalizedMeanGap n D s ≤ B*(orderLog s)^L / ((s:ℝ)+1)^32 := by
  obtain ⟨j,hj⟩ := eventual_radial_meanGap_identities (D := D) hn
  obtain ⟨k, hk, hi⟩ := GapRegularity.hasIntegrableGaps (D := D) hn
  obtain ⟨i, hh⟩ := eventually_atTop.mp h
  let R := meanRadius n D
  let A := annularMeanRadius n D
  have ha : 0 < A := annularMeanRadius_pos (by omega) _
  have hr : 0 < R := meanRadius_pos (by omega) _
  refine ⟨(C/A)*max R 1, mul_pos (div_pos hC ha) (hr.trans_le (le_max_left ..)),
    max i (max j k), by omega, ?_⟩
  intro s hs
  obtain ⟨hraw,hann⟩ := hj s (by omega)
  let t := (orderLog s)^L / ((s:ℝ)+1)^32
  have ht : 0 ≤ t := div_nonneg (pow_nonneg (zero_le_one.trans (one_le_orderLog _)) _) (by positivity)
  have hnorm : normalizedMeanGap n D s ≤ (C/A)*t := by
    calc _ ≤ (C*t)/A := by
           apply (le_div_iff₀ ha).mpr
           rw [mul_comm, ← hann]
           simpa [t, mul_div_assoc] using hh s (by omega)
         _ = _ := by ring
  obtain ⟨hir,hiz⟩ := hi s (by omega)
  refine ⟨hir,hiz,?_,?_⟩
  · rw [hraw]
    calc R * normalizedMeanGap n D s ≤ R*((C/A)*t) := mul_le_mul_of_nonneg_left hnorm hr.le
         _ ≤ max R 1*((C/A)*t) := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
         _ = _ := by dsimp [t]; ring
  · calc _ ≤ (C/A)*t := hnorm
         _ ≤ max R 1*((C/A)*t) := le_mul_of_one_le_left (by positivity) (le_max_right ..)
         _ = _ := by dsimp [t]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
