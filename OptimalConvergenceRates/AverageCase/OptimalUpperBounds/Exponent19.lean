import OptimalConvergenceRates.AverageCase.GapRadialTransfer
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HierarchyHeightEvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ResolutionKernel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalHeightMean

/-! # An exponent 19 upper bound for the mean sphere SOS gap

The height tail has mass of order `r ^ 14` up to height `D * r ^ 5` and decays as the
fourteenth power above that height. Its integral is therefore of order `r ^ 19`.
With the resolution `(1 + log (s + 2)) ^ 2 / (s + 1)`, the logarithmic power is 38. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open Kostlan OptimalBounds

/-- Integrating a tail bounded by `q` up to `b` and by `q * (b / t) ^ 2` thereafter. -/
private theorem integral_quadratic_tail (p : ℝ → ℝ≥0∞) {M b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q)
    (hsmall : ∀ t ∈ Ioo (0 : ℝ) M, t ≤ b → p t ≤ ENNReal.ofReal q)
    (hlarge : ∀ t ∈ Ioo (0 : ℝ) M, b < t → p t ≤ ENNReal.ofReal (q * (b / t) ^ 2)) :
    ∫⁻ t in Ioo (0 : ℝ) M, p t ≤ ENNReal.ofReal (2 * q * b) := by
  let f := (Ioc (0 : ℝ) b).indicator (fun _ ↦ ENNReal.ofReal q)
  let g := (Ioi b).indicator fun t : ℝ ↦ ENNReal.ofReal (q * b ^ 2) * ENNReal.ofReal (t ^ (-2 : ℝ))
  have hi : ∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (-2 : ℝ)) = ENNReal.ofReal b⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb)
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
        (fun t ht ↦ Real.rpow_nonneg (hb.trans ht).le _)),
      integral_Ioi_rpow_of_lt (by norm_num) hb]
    norm_num [Real.rpow_neg_one]
  calc
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) M, f t + g t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      by_cases h : t ≤ b
      · have ht' : t ∈ Ioc (0 : ℝ) b := ⟨ht.1, h⟩
        simpa [f, g, ht', not_lt.mpr h] using hsmall t ht h
      · have ht' : b < t := lt_of_not_ge h
        have hprod : q * (b / t) ^ 2 = (q * b ^ 2) * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht.1.le, Real.rpow_two, div_pow, div_eq_mul_inv]
          ring
        calc
          p t ≤ ENNReal.ofReal (q * (b / t) ^ 2) := hlarge t ht ht'
          _ = g t := by
            rw [hprod, ENNReal.ofReal_mul (by positivity)]
            simp only [g, indicator_of_mem (show t ∈ Ioi b from ht')]
          _ ≤ f t + g t := le_add_left le_rfl
    _ ≤ ∫⁻ t, f t + g t := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * q * b) := by
      dsimp only [f, g]
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
        lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero,
        lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi,
        ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring

private theorem annular_mean_upper_nineteen {k d : ℕ} (hd : 3 ≤ 2 * d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in atTop,
      annularMeanGap (3 + k + 1) (2 * d) s ≤ C * (orderLog s) ^ 38 / ((s : ℝ) + 1) ^ 19 := by
  let n := 3 + k
  obtain ⟨L, A, ρ, D, J, V, γ, hL, _, hρ, hD, hJ, hV, hγ, hheight⟩ :=
    hierarchy_height_event (k := k) hd
  obtain ⟨j, _, hrep⟩ := GapRegularity.exists_fixedDegreeRepair (n := n + 1) (D := 2 * d)
    (by dsimp [n]; omega)
  have hL' : 0 < (L : ℝ) / 2 := div_pos (by exact_mod_cast hL) (by norm_num)
  refine ⟨V * 8 ^ n + 2 * J * D, by positivity, ?_⟩
  filter_upwards [(resolution_tendsto_zero 2).eventually_le_const hL',
    resolution_kernel (u := 1) zero_lt_one hγ (le_refl 0) 0 0 n (240 * (A : ℝ) / ρ),
    eventually_ge_atTop (max j (A * (2 * d)))] with s hrL hkernel hs
  let r := resolution 2 s
  have hr : 0 < r := resolution_pos 2 s
  obtain ⟨hsr, hglue⟩ := hkernel r (by simp [r])
  have hsρ : 240 * (A : ℝ) ≤ s * (ρ * r) := by
    simpa only [mul_right_comm (s : ℝ) r ρ, mul_assoc] using (div_le_iff₀ hρ).mp hsr
  obtain ⟨hcap, hzero, htail⟩ := hheight hr hrL s hsρ (by omega)
  let E := V * (8 * (s : ℝ)) ^ n * Real.exp (-γ * s * r)
  let Y (G : Form (n + 1) (2 * d)) := sphereSOSError G.toMvPolynomial s
  let μ := law (n + 1) (2 * d)
  let S := radiusAnnulus (n + 1) (2 * d)
  let P (t : ℝ) := {G : Form (n + 1) (2 * d) | G.bwNorm ≤ 2 ∧ E + t < Y G}
  let b := D * r ^ 5
  let q := J * r ^ 14
  have hb : 0 < b := mul_pos hD (pow_pos hr _)
  have hq : 0 < q := mul_pos hJ (pow_pos hr _)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hY : Measurable Y := (GapRegularity.continuous_sphereSOSError (by omega) hrep
    (show j ≤ s by omega)).measurable
  have hmean := terminal_height_mean μ (measurableSet_radiusAnnulus ..) Y hY hE
    (show 0 ≤ D * r ^ 4 by positivity)
    (fun G hG ↦ (hcap G hG.2).trans_eq (add_comm _ _)) ∅ P
    (fun _ _ _ hG ↦ Or.inr ⟨hG.1.2, hG.2⟩)
  have htailMean : ∫⁻ t in Ioo (0 : ℝ) (D * r ^ 4), μ (P t) ≤ ENNReal.ofReal (2 * q * b) := by
    apply integral_quadratic_tail _ hb hq.le
    · intro t ht _
      apply le_trans _ hzero
      apply measure_mono
      intro G hG
      exact ⟨hG.1, lt_trans (lt_add_of_pos_right E ht.1) hG.2⟩
    · intro t ht hbt
      let a := b / t
      have ha : 0 < a := div_pos hb ht.1
      have ha₁ : a ≤ 1 := (div_le_one ht.1).mpr hbt.le
      have hra : r ≤ a := by
        apply (le_div_iff₀ ht.1).mpr
        calc r * t ≤ r * (D * r ^ 4) := mul_le_mul_of_nonneg_left ht.2.le hr.le
             _ = b := by dsimp [b]; ring
      have hba : D * r ^ 5 / a = t := by change b / (b / t) = t; field_simp
      calc
        μ (P t) ≤ ENNReal.ofReal (q * a ^ 14) := by
          have H : μ {G : Form (n + 1) (2 * d) | G.bwNorm ≤ 2 ∧ D * r ^ 5 / a + E < Y G} ≤
              ENNReal.ofReal (q * a ^ 14) := htail a hra ha₁
          simpa only [P, hba, add_comm t E] using H
        _ ≤ ENNReal.ofReal (q * a ^ 2) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ha.le ha₁ (by decide : 2 ≤ 14)) hq.le)
  have hi := GapRegularity.integrable_sphereSOSError_law (by omega) hrep (show j ≤ s by omega)
  have hn := GapRegularity.sphereSOSError_nonneg_of_repair (by omega) hrep (show j ≤ s by omega)
  have hAnn : annularMeanGap (n + 1) (2 * d) s ≤ E + 2 * q * b := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    change ENNReal.ofReal (∫ G in S, Y G ∂μ) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn),
      ENNReal.ofReal_add hE (by positivity)]
    simpa only [measure_empty, mul_zero, add_zero] using
      hmean.trans (add_le_add le_rfl htailMean)
  let x := (s : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hp : r ^ 19 = (orderLog s) ^ 38 / x ^ 19 := by
    dsimp only [r, resolution, x]
    rw [div_pow, ← pow_mul]
  have hpow : 1 / x ^ 32 ≤ r ^ 19 := by
    rw [hp]
    exact (one_div_le_one_div_of_le (pow_pos hx' _) (pow_le_pow_right₀ hx
      (by decide : 19 ≤ 32))).trans (div_le_div_of_nonneg_right
        (one_le_pow₀ (one_le_orderLog s)) (pow_nonneg hx'.le _))
  have hE' : E ≤ (V * 8 ^ n) * r ^ 19 := by
    calc E = V * ((8 * (s : ℝ)) ^ n * Real.exp (-γ * s * r)) := mul_assoc ..
         _ ≤ V * ((8 : ℝ) ^ n / x ^ 32) := mul_le_mul_of_nonneg_left
           (by simpa only [zero_mul, Real.exp_zero, mul_one] using hglue) hV.le
         _ = (V * 8 ^ n) * (1 / x ^ 32) := by ring
         _ ≤ (V * 8 ^ n) * r ^ 19 := mul_le_mul_of_nonneg_left hpow (by positivity)
  calc
    annularMeanGap (n + 1) (2 * d) s ≤ E + 2 * q * b := hAnn
    _ ≤ (V * 8 ^ n) * r ^ 19 + 2 * q * b := add_le_add hE' le_rfl
    _ = (V * 8 ^ n + 2 * J * D) * r ^ 19 := by dsimp [q, b]; ring
    _ = _ := by rw [hp, mul_div_assoc]

/-- The raw and BW-normalized means satisfy the same upper bound with logarithmic power 38. -/
theorem kostlan_raw_and_normalized_meanGap_upper_nineteen_logPow38 {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ 38 / ((s : ℝ) + 1) ^ 19 ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ 38 / ((s : ℝ) + 1) ^ 19 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d, hd⟩ := hev
  obtain ⟨C, hC, hannular⟩ := annular_mean_upper_nineteen (k := k) (d := d) (by omega)
  rw [← show n = 3 + k + 1 by omega, ← show D = 2 * d by omega] at hannular
  obtain ⟨i, hi⟩ := eventually_atTop.mp hannular
  obtain ⟨j, hj⟩ := eventual_radial_meanGap_identities (D := D) (show 3 ≤ n by omega)
  obtain ⟨m, hm, hint⟩ := GapRegularity.hasIntegrableGaps (D := D) (show 3 ≤ n by omega)
  let R := meanRadius n D
  let A := annularMeanRadius n D
  have ha : 0 < A := annularMeanRadius_pos (by omega) _
  have hr : 0 < R := meanRadius_pos (by omega) _
  refine ⟨(C / A) * max R 1, mul_pos (div_pos hC ha) (hr.trans_le (le_max_left ..)),
    max i (max j m), by omega, ?_⟩
  intro s hs
  obtain ⟨hraw, hann⟩ := hj s (by omega)
  let t := (orderLog s) ^ 38 / ((s : ℝ) + 1) ^ 19
  have ht : 0 ≤ t := div_nonneg (pow_nonneg (zero_le_one.trans (one_le_orderLog _)) _)
    (by positivity)
  have hnorm : normalizedMeanGap n D s ≤ (C / A) * t := by
    calc _ ≤ (C * t) / A := by
           apply (le_div_iff₀ ha).mpr
           rw [mul_comm, ← hann]
           simpa [t, mul_div_assoc] using hi s (by omega)
         _ = _ := by ring
  obtain ⟨hir, hiz⟩ := hint s (by omega)
  refine ⟨hir, hiz, ?_, ?_⟩
  · rw [hraw]
    calc R * normalizedMeanGap n D s ≤ R * ((C / A) * t) := mul_le_mul_of_nonneg_left hnorm hr.le
         _ ≤ max R 1 * ((C / A) * t) := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
         _ = _ := by dsimp [t]; ring
  · calc _ ≤ (C / A) * t := hnorm
         _ ≤ max R 1 * ((C / A) * t) := le_mul_of_one_le_left (by positivity) (le_max_right ..)
         _ = _ := by dsimp [t]; ring

/-- A common polylogarithmic upper bound for the two actual expectations at exponent 19. -/
theorem kostlan_raw_and_normalized_meanGap_upper_nineteen {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 19 ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 19 := by
  obtain ⟨C, hC, h⟩ := kostlan_raw_and_normalized_meanGap_upper_nineteen_logPow38 hn hD hev
  exact ⟨C, 38, hC, h⟩

/-- Exponent 19 upper bound for the raw Kostlan mean sphere SOS gap. -/
theorem kostlan_meanGap_upper_nineteen {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 19 := by
  obtain ⟨C, L, hC, s₀, hs₀, h⟩ := kostlan_raw_and_normalized_meanGap_upper_nineteen hn hD hev
  exact ⟨C, L, hC, s₀, hs₀, fun s hs ↦ ⟨(h s hs).1, (h s hs).2.2.1⟩⟩

/-- Exponent 19 upper bound for the BW-normalized Kostlan mean sphere SOS gap. -/
theorem normalizedKostlan_meanGap_upper_nineteen {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 19 := by
  obtain ⟨C, L, hC, s₀, hs₀, h⟩ := kostlan_raw_and_normalized_meanGap_upper_nineteen hn hD hev
  exact ⟨C, L, hC, s₀, hs₀, fun s hs ↦ ⟨(h s hs).2.1, (h s hs).2.2.2⟩⟩

/-- The same estimate for the mean taken directly against the normalized Kostlan law. -/
theorem normalizedLaw_meanGap_upper_nineteen {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (normalizedLaw n D) ∧
      (∫ G : Form n D, sphereSOSError G.toMvPolynomial s ∂normalizedLaw n D) ≤
        C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 19 := by
  obtain ⟨C, L, hC, j, _, hj⟩ := normalizedKostlan_meanGap_upper_nineteen hn hD hev
  obtain ⟨k, _, hk⟩ := GapRegularity.exists_fixedDegreeRepair (n := n) (D := D) (by omega)
  refine ⟨C, L, hC, max j k, ?_⟩
  intro s hs
  have hm := (GapRegularity.continuous_sphereSOSError (by omega : 0 < n) hk
    (show k ≤ s by omega)).measurable
  have hmap := (Form.measurable_bwNormalize (D := D) (n := n)).aemeasurable (μ := law n D)
  obtain ⟨hi, hz⟩ := hj s (by omega)
  unfold normalizedLaw
  rw [integral_map hmap hm.aestronglyMeasurable]
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hmap).mpr hi, hz⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
