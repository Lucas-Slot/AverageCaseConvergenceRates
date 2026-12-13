import OptimalConvergenceRates.AverageCase.OptimalBoundsCommon

/-! Conversion of the bounded moving-family probability to the two mean lower bounds. -/

noncomputable section

open MeasureTheory
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan OptimalBounds

/-- The superlevel event retained by the moving family, including its uniform radius bound. -/
def boundedGapEvent (n D s : ℕ) (a B : ℝ) : Set (Form n D) :=
  {G | a / ((s : ℝ) + 1)^4 ≤ sphereSOSError G.toMvPolynomial s ∧ G.bwNorm ≤ B}

private theorem lower_mean_of_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {A : Set Ω} {a b t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hA : ∀ x ∈ A, a/t^4 ≤ f x) (hμ : b/t^28 ≤ μ.real A) :
    a*b/t^32 ≤ ∫ x, f x ∂μ := by
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hn) hf (a/t^4)
  have he : μ.real A ≤ μ.real {x | a/t^4 ≤ f x} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hA)
  calc
    _ = a/t^4 * (b/t^28) := by ring
    _ ≤ a/t^4 * μ.real {x | a/t^4 ≤ f x} :=
      mul_le_mul_of_nonneg_left (hμ.trans he) (by positivity)
    _ ≤ _ := hm

/-- The same compact hard event controls the raw and normalized models.
The constants differ by at most the radius bound of the event. -/
theorem mean_bounds_of_boundedGapEvent {n D : ℕ} (hn : 3 ≤ n)
    {a b B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ j : ℕ, ∀ s ≥ j,
      b / ((s : ℝ) + 1)^28 ≤ (law n D).real (boundedGapEvent n D s a B) →
      a*b / ((s : ℝ) + 1)^32 ≤ rawMeanGap n D s ∧
      (a/B)*b / ((s : ℝ) + 1)^32 ≤ normalizedMeanGap n D s := by
  obtain ⟨i, _, hi⟩ := GapRegularity.hasIntegrableGaps (D := D) hn
  obtain ⟨k, hk⟩ := eventual_gap_eq_radius_mul_normalized (D := D) hn
  obtain ⟨_, j, _, _, hq⟩ := eventual_quartic_bound (D := D) hn
  refine ⟨max i (max k j), ?_⟩
  intro s hs hμ
  have hnG (G : Form n D) := (hq s (by omega) G).1
  obtain ⟨hu, hz⟩ := hi s (by omega)
  constructor
  · exact lower_mean_of_mass hu hnG ha.le (by positivity) (fun _ hx ↦ hx.1) hμ
  · apply lower_mean_of_mass hz (fun G ↦ hnG G.bwNormalize) (div_nonneg ha.le hB.le)
      (by positivity) _ hμ
    intro G hG
    obtain ⟨he, hnorm⟩ := hG
    rw [hk s (by omega) G] at he
    have hm := he.trans (mul_le_mul_of_nonneg_right hnorm (hnG G.bwNormalize))
    calc
      _ = (a/((s : ℝ)+1)^4)/B := by ring
      _ ≤ _ := (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hm)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
