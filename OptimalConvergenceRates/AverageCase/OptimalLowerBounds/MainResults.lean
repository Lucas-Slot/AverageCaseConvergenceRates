import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.NonsingularFamily

/-! Sharp lower bounds for the mean sphere SOS error of a Kostlan form. -/

noncomputable section

open MeasureTheory
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan OptimalBounds

/-- A bounded family of objectives has probability of order at least `(s+1)⁻²⁸`
and relaxation error of order at least `(s+1)⁻⁴`. -/
theorem kostlan_boundedGapEvent_lower {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 0 < B ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      b / ((s:ℝ)+1)^28 ≤ (law n D).real (boundedGapEvent n D s a B) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d,hde⟩ := hev
  have he : D = 2*d := by omega
  rw [he]
  have hd : 2 ≤ d := by omega
  exact hard_event_mass_of_nonsingular (h := h) hd
    (fun c hc ↦ movingCoefficientDerivative_det_ne_zero hd hc)

theorem kostlan_gap_probability_lower {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      b / ((s:ℝ)+1)^28 ≤ (law n D).real {G : Form n D |
        a / ((s:ℝ)+1)^4 ≤ sphereSOSError G.toMvPolynomial s} := by
  obtain ⟨a,b,B,ha,hb,_,s₀,he⟩ := kostlan_boundedGapEvent_lower hn hD hev
  exact ⟨a,b,ha,hb,s₀,fun s hs ↦ (he s hs).trans (measureReal_mono (fun _ hx ↦ hx.1))⟩

private theorem mean_lower_pair {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀, c / ((s:ℝ)+1)^32 ≤ rawMeanGap n D s ∧
      c / ((s:ℝ)+1)^32 ≤ normalizedMeanGap n D s := by
  obtain ⟨a,b,B,ha,hb,hB,j,he⟩ := kostlan_boundedGapEvent_lower hn hD hev
  obtain ⟨k,hk⟩ := mean_bounds_of_boundedGapEvent (n := n) (D := D) (b := b) (by omega) ha hB
  refine ⟨min (a*b) ((a/B)*b), lt_min (mul_pos ha hb) (mul_pos (div_pos ha hB) hb), max j k, ?_⟩
  intro s hs
  obtain ⟨hr,hz⟩ := hk s (by omega) (he s (by omega))
  exact ⟨(div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans hr,
    (div_le_div_of_nonneg_right (min_le_right ..) (by positivity)).trans hz⟩

theorem kostlan_meanGap_lower_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      c / ((s:ℝ)+1)^32 ≤ rawMeanGap n D s := by
  obtain ⟨c,hc,j,hj⟩ := mean_lower_pair hn hD hev
  obtain ⟨k,hk,hi⟩ := GapRegularity.hasIntegrableGaps (n := n) (D := D) (by omega)
  exact ⟨c,hc,max j k,by omega,fun s hs ↦ ⟨(hi s (by omega)).1, (hj s (by omega)).1⟩⟩

theorem normalizedKostlan_meanGap_lower_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      c / ((s:ℝ)+1)^32 ≤ normalizedMeanGap n D s := by
  obtain ⟨c,hc,j,hj⟩ := mean_lower_pair hn hD hev
  obtain ⟨k,hk,hi⟩ := GapRegularity.hasIntegrableGaps (n := n) (D := D) (by omega)
  exact ⟨c,hc,max j k,by omega,fun s hs ↦ ⟨(hi s (by omega)).2, (hj s (by omega)).2⟩⟩

theorem normalizedLaw_meanGap_lower_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (normalizedLaw n D) ∧
      c / ((s:ℝ)+1)^32 ≤ ∫ G : Form n D, sphereSOSError G.toMvPolynomial s ∂normalizedLaw n D := by
  obtain ⟨c,hc,j,_,hj⟩ := normalizedKostlan_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨k,K,hk⟩ := GapRegularity.exists_fixedDegreeRepair (n := n) (D := D) (by omega)
  refine ⟨c,hc,max j k,?_⟩
  intro s hs
  have hm := (GapRegularity.continuous_sphereSOSError (by omega : 0 < n) hk (show k ≤ s by omega)).measurable
  have hmap := Form.measurable_bwNormalize (D := D) (n := n) |>.aemeasurable (μ := law n D)
  obtain ⟨hi,hz⟩ := hj s (by omega)
  unfold normalizedLaw
  rw [integral_map hmap hm.aestronglyMeasurable]
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hmap).mpr hi, hz⟩

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
