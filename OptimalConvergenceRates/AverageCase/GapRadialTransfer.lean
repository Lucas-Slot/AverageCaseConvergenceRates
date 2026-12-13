import OptimalConvergenceRates.AverageCase.Kostlan.RadialMoments
import OptimalConvergenceRates.AverageCase.OptimalBoundsCommon

/-! Exact annular and full Gaussian transfer for the hierarchy gap. -/

noncomputable section

open MeasureTheory Set
namespace OptimalConvergenceRates.AverageCase.OptimalBounds
open Kostlan

def annularMeanGap (n D s : ℕ) : ℝ :=
  ∫ G in radiusAnnulus n D, sphereSOSError G.toMvPolynomial s ∂law n D

theorem eventual_radial_meanGap_identities {n D : ℕ} (hn : 3 ≤ n) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      rawMeanGap n D s = meanRadius n D * normalizedMeanGap n D s ∧
      annularMeanGap n D s = annularMeanRadius n D * normalizedMeanGap n D s := by
  obtain ⟨j,hj⟩ := eventual_gap_eq_radius_mul_normalized (D := D) hn
  obtain ⟨k,K,hk⟩ := GapRegularity.exists_fixedDegreeRepair (D := D) hn
  refine ⟨max j k, ?_⟩
  intro s hs
  let f (G : Form n D) := sphereSOSError G.toMvPolynomial s
  have hf : Measurable f := (GapRegularity.continuous_sphereSOSError (by omega) hk (show k ≤ s by omega)).measurable
  have hscale (G : Form n D) : f G = f G.bwNormalize * G.bwNorm := by
    exact (hj s (by omega) G).trans (mul_comm ..)
  constructor
  · calc rawMeanGap n D s = ∫ G, f G.bwNormalize * G.bwNorm ∂law n D :=
           integral_congr_ae (ae_of_all _ hscale)
         _ = normalizedMeanGap n D s * meanRadius n D :=
           integral_law_normalized_mul_radius (by omega) hf (w := id) measurable_id
         _ = _ := mul_comm .. 
  · classical
    let w : ℝ → ℝ := (Icc (1:ℝ) 2).indicator id
    have hw : Measurable w := measurable_id.indicator measurableSet_Icc
    have hi (G : Form n D) : (radiusAnnulus n D).indicator f G = f G.bwNormalize * w G.bwNorm := by
      by_cases h : G.bwNorm ∈ Icc (1:ℝ) 2
      · simp only [radiusAnnulus, mem_preimage, w, indicator_of_mem h, id_eq]
        rw [indicator_of_mem (show G ∈ Form.bwNorm ⁻¹' Icc (1:ℝ) 2 from h)]
        exact hscale G
      · rw [indicator_of_notMem (show G ∉ radiusAnnulus n D from h)]
        simp [w,h]
    have hr : ∫ G, w G.bwNorm ∂law n D = annularMeanRadius n D := by
      rw [annularMeanRadius, ← integral_indicator (measurableSet_radiusAnnulus n D)]
      rfl
    calc annularMeanGap n D s = ∫ G, (radiusAnnulus n D).indicator f G ∂law n D :=
           (integral_indicator (measurableSet_radiusAnnulus n D)).symm
         _ = ∫ G, f G.bwNormalize * w G.bwNorm ∂law n D := integral_congr_ae (ae_of_all _ hi)
         _ = normalizedMeanGap n D s * ∫ G, w G.bwNorm ∂law n D :=
           integral_law_normalized_mul_radius (by omega) hf hw
         _ = _ := by rw [hr, mul_comm]

end OptimalConvergenceRates.AverageCase.OptimalBounds
