/-
  Expectation splitting into the conditioned good event and quartic fallback bad event.
-/
import OptimalConvergenceRates.AverageCase.UpperBounds.GapIntegrability
import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventBounds
import OptimalConvergenceRates.AverageCase.UpperBounds.NormalizedTail

open MeasureTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The quantitative expectation split.  The first summand is the conditioned good-event
bound; the second is the quartic fallback multiplied by the quadratic bad-event tail. -/
theorem exists_kostlan_expectation_split_bounds {n D : ℕ} (hn : 3 ≤ n)
    (htail : HasNormalizedSmallHessianTail n D)
    (hconditioned : HasConditionedCertificateExponentFive n D) :
    ∃ A B t₀ : ℝ, ∃ s₀ : ℕ,
      0 < A ∧ 0 < B ∧ 0 < t₀ ∧ 0 < s₀ ∧
      ∀ (t : ℝ) (s : ℕ), 0 < t → t < t₀ → s₀ ≤ s →
        (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
            A * meanRadius n D / (t ^ 36 * (s : ℝ) ^ 24) +
              B * t ^ 2 / (s : ℝ) ^ 4 ∧
        (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
            A / (t ^ 36 * (s : ℝ) ^ 24) + B * t ^ 2 / (s : ℝ) ^ 4 := by
  obtain ⟨Ct, tt, hCt, htt, htailBound⟩ := htail
  obtain ⟨Cg, tg, sg, hCg, htg, hsg, hgoodBound⟩ :=
    hasConditionedGapBounds_of_certificate hn hconditioned
  obtain ⟨Cf, sf, hCf, hsf, hfallback⟩ := hasQuarticFallback (D := D) hn
  obtain ⟨si, hsi, hintegrable⟩ := hasIntegrableGaps (D := D) hn
  refine ⟨Cg, Cf * Ct, min tt tg, max (max sg sf) si,
    hCg, mul_pos hCf hCt, lt_min htt htg,
    lt_of_lt_of_le hsg ((le_max_left sg sf).trans (le_max_left _ _)), ?_⟩
  intro t s ht ht₀ hs
  have htt' : t < tt := ht₀.trans_le (min_le_left _ _)
  have htg' : t < tg := ht₀.trans_le (min_le_right _ _)
  have hsgs : sg ≤ s := (le_max_left sg sf).trans (le_max_left (max sg sf) si) |>.trans hs
  have hsfs : sf ≤ s := (le_max_right sg sf).trans (le_max_left (max sg sf) si) |>.trans hs
  have hsis : si ≤ s := (le_max_right (max sg sf) si).trans hs
  have hspos : 0 < s := hsf.trans_le hsfs
  obtain ⟨hE, hprob, hradIntegrable, hradTail⟩ := htailBound t ht htt'
  obtain ⟨hrawIntegrable, hnormalizedIntegrable⟩ := hintegrable s hsis
  let E := normalizedSmallHessianCover n D t
  let goodTerm := Cg / (t ^ 36 * (s : ℝ) ^ 24)
  let badTerm := Cf / (s : ℝ) ^ 4
  have hgoodTerm : 0 ≤ goodTerm := by
    dsimp [goodTerm]
    positivity
  have hbadTerm : 0 ≤ badTerm := by
    dsimp [badTerm]
    positivity
  have hnormalizedFallback (G : Form n D) :
      sphereSOSError G.bwNormalize.toMvPolynomial s ≤ badTerm := by
    have hfb := hfallback G.bwNormalize s hsfs
    calc
      sphereSOSError G.bwNormalize.toMvPolynomial s ≤
          Cf * G.bwNormalize.bwNorm / (s : ℝ) ^ 4 := hfb
      _ ≤ Cf * 1 / (s : ℝ) ^ 4 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Form.bwNorm_bwNormalize_le_one G) hCf.le)
          (by positivity)
      _ = badTerm := by simp [badTerm]
  have hrawPointwise (G : Form n D) :
      sphereSOSError G.toMvPolynomial s ≤
        goodTerm * G.bwNorm + badTerm * E.indicator (fun H : Form n D ↦ H.bwNorm) G := by
    by_cases hGE : G ∈ E
    · rw [indicator_of_mem hGE]
      have hfb := hfallback G s hsfs
      have hgoodNonneg : 0 ≤ goodTerm * G.bwNorm :=
        mul_nonneg hgoodTerm (Form.bwNorm_nonneg G)
      calc
        sphereSOSError G.toMvPolynomial s ≤ Cf * G.bwNorm / (s : ℝ) ^ 4 := hfb
        _ = badTerm * G.bwNorm := by
          dsimp [badTerm]
          ring
        _ ≤ goodTerm * G.bwNorm + badTerm * G.bwNorm :=
          le_add_of_nonneg_left hgoodNonneg
    · rw [indicator_of_notMem hGE, mul_zero, add_zero]
      have hnotExact : G ∉ normalizedSmallHessianEvent n D t := fun hbad ↦
        hGE (normalizedSmallHessianEvent_subset_cover (by omega) ht hbad)
      have hgood := (hgoodBound G t s hnotExact ht htg' hsgs).2
      calc
        sphereSOSError G.toMvPolynomial s ≤
            Cg * G.bwNorm / (t ^ 36 * (s : ℝ) ^ 24) := hgood
        _ = goodTerm * G.bwNorm := by
          dsimp [goodTerm]
          ring
  have hnormalizedPointwise (G : Form n D) :
      sphereSOSError G.bwNormalize.toMvPolynomial s ≤
        goodTerm + badTerm * E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G := by
    by_cases hGE : G ∈ E
    · rw [indicator_of_mem hGE]
      have hfb := hnormalizedFallback G
      linarith
    · rw [indicator_of_notMem hGE, mul_zero, add_zero]
      have hnotExact : G ∉ normalizedSmallHessianEvent n D t := fun hbad ↦
        hGE (normalizedSmallHessianEvent_subset_cover (by omega) ht hbad)
      exact (hgoodBound G t s hnotExact ht htg' hsgs).1
  have hrawGoodIntegrable : Integrable (fun G : Form n D ↦ goodTerm * G.bwNorm)
      (law n D) := (integrable_bwNorm n D).const_mul goodTerm
  have hrawBadIntegrable : Integrable
      (fun G : Form n D ↦ badTerm * E.indicator (fun H : Form n D ↦ H.bwNorm) G)
      (law n D) := hradIntegrable.const_mul badTerm
  have hrawMajorant : Integrable
      (fun G : Form n D ↦
        goodTerm * G.bwNorm + badTerm * E.indicator (fun H : Form n D ↦ H.bwNorm) G)
      (law n D) := hrawGoodIntegrable.add hrawBadIntegrable
  have honeIndicator : Integrable (E.indicator (fun _G : Form n D ↦ (1 : ℝ))) (law n D) :=
    (integrable_const 1).indicator₀ hE
  have hnormalizedGoodIntegrable : Integrable (fun _G : Form n D ↦ goodTerm) (law n D) :=
    integrable_const goodTerm
  have hnormalizedBadIntegrable : Integrable
      (fun G : Form n D ↦ badTerm * E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G)
      (law n D) := honeIndicator.const_mul badTerm
  have hnormalizedMajorant : Integrable
      (fun G : Form n D ↦
        goodTerm + badTerm * E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G)
      (law n D) := hnormalizedGoodIntegrable.add hnormalizedBadIntegrable
  have hindicator :
      ∫ G : Form n D, E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G ∂(law n D) =
        (law n D).real E := by
    simpa [E] using (integral_indicator_one₀ (law n D) hE)
  have hrawIntegral :
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        goodTerm * meanRadius n D + badTerm * (Ct * t ^ 2) := by
    calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
          ∫ G : Form n D,
            (goodTerm * G.bwNorm +
              badTerm * E.indicator (fun H : Form n D ↦ H.bwNorm) G) ∂(law n D) :=
        integral_mono hrawIntegrable hrawMajorant hrawPointwise
      _ = goodTerm * meanRadius n D +
          badTerm * ∫ G : Form n D,
            E.indicator (fun H : Form n D ↦ H.bwNorm) G ∂(law n D) := by
        rw [integral_add hrawGoodIntegrable hrawBadIntegrable, integral_const_mul,
          integral_const_mul]
        rfl
      _ ≤ goodTerm * meanRadius n D + badTerm * (Ct * t ^ 2) := by
        gcongr
  have hnormalizedIntegral :
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        goodTerm + badTerm * (Ct * t ^ 2) := by
    calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
          ∫ G : Form n D,
            (goodTerm + badTerm * E.indicator (fun _H : Form n D ↦ (1 : ℝ)) G)
              ∂(law n D) :=
        integral_mono hnormalizedIntegrable hnormalizedMajorant
          hnormalizedPointwise
      _ = goodTerm + badTerm * (law n D).real E := by
        rw [integral_add hnormalizedGoodIntegrable hnormalizedBadIntegrable,
          integral_const, integral_const_mul, hindicator]
        simp
      _ ≤ goodTerm + badTerm * (Ct * t ^ 2) := by
        gcongr
  refine ⟨?_, ?_⟩
  · calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
          goodTerm * meanRadius n D + badTerm * (Ct * t ^ 2) := hrawIntegral
      _ = Cg * meanRadius n D / (t ^ 36 * (s : ℝ) ^ 24) +
          (Cf * Ct) * t ^ 2 / (s : ℝ) ^ 4 := by
        dsimp [goodTerm, badTerm]
        ring
  · calc
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
          goodTerm + badTerm * (Ct * t ^ 2) := hnormalizedIntegral
      _ = Cg / (t ^ 36 * (s : ℝ) ^ 24) +
          (Cf * Ct) * t ^ 2 / (s : ℝ) ^ 4 := by
        dsimp [goodTerm, badTerm]
        ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
