import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticShellHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTrueQuarticBins
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedShellHeightMean

/-! The separated-shell mean reduces to the large-quartic dyadic charts of the sampled form.
The small-quartic branch has a uniform cost after dividing out the sampling volume. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem binaryQuarticValue_le_five_norm (q : Fin 5 → ℝ) (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
    |binaryQuarticValue q (v 0) (v 1)| ≤ 5 * ‖q‖ := by
  let m (i : Fin 5) := q i * v 0 ^ (4 - i.val) * v 1 ^ i.val
  have he : binaryQuarticValue q (v 0) (v 1) = ∑ i, m i := by
    simp [m, binaryQuarticValue, Fin.sum_univ_succ] <;> ring
  have hf (i : Fin 2) (k : ℕ) : |v i| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) ((norm_le_pi_norm v i).trans hv)
  have hm (i : Fin 5) : |m i| ≤ ‖q‖ := by
    simp only [m, abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (hf 1 _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hf 0 _)).trans (norm_le_pi_norm q i))
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ ↦ hm i)).trans_eq (by simp))

private theorem flag_height_cancel (h : ℕ) {r l v A D : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hv : 0 < v) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    (((3 + h) + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v * (r ^ (6 + 4 * h) * l ^ h / l ^ 3)))⁻¹ *
      (ENNReal.ofReal A * ENNReal.ofReal (D * (r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32)) =
      ENNReal.ofReal (((((3 + h) + 1 : ℕ) : ℝ) * A * D / v) * r ^ 32) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- All remaining sampled stops in the separated-shell height estimate have an actual dyadic
quartic chart. The cutoff `L` can be chosen after the stopping constants. -/
theorem dyadic_quartic_shell_height_above_cutoff (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      ∃ V₀ C₁ ε D : ℝ, 0 < C₁ ∧ 0 < ε ∧ 0 ≤ D ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2 * l ≤ 1 → 0 < r → r ≤ 1 / 2 →
        r / l ≤ ε → τ⁻¹ ≤ S → 0 < L → R' ≤ pathRadiusFraction c (3 + h) * r → V₀ ≤ V' →
        3 + 2 * (1 + h)^2 + ((3 + h) - 2) ≤ N →
      ∀ g : Form ((3 + h) + 1) (2 * d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g →
      (∀ {F : Form ((3 + h) + 1) (2 * d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3 + h)}
        {P : StoppingInput (3 + h)} {a : ℝ} {ha : 0 < a},
        let p := physicalFlagParameters θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ max Z (Z^2) → p = (frameParameters p.1 U).1 →
        ‖frameParameters p.1 U‖ ≤ max Z (Z^2) → P.r = r → l ≤ a → a ≤ 2 * l →
        (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p.1 U F
          (derivativeSlotEmbedding (by omega) i)| ≤ C₀ * jetWidth r a (slotKind i)) →
        ∀ T : SampledPlanarResidual F p.1 U P a δ ha hδ c B R t H J M Q V,
          let q := (movingRealRows (realChartValue T.b) 0).2.2
          ∀ (i : Fin 5) (m n z : ℤ),
            let u := realQuarticAxisRow q (quarticTestAxis i)
            let A := (2 : ℝ)^m
            let j := (2 : ℝ)^n
            let b := j * z
            let σ := r / (a * j) / (Real.sqrt A * j^2)
            r / a < ‖q‖ → ‖q‖ / 200 ≤ u 0 → u 0 ≤ C₁ * ‖q‖ → |depressionShear u| ≤ C₁ →
            SignedQuarticBin u (signedWidthFloor L (r / l)) m n z → |(z : ℝ)| ≤ C₁ / j + 1 →
            σ ≤ 1 / L → (1 / (16 * L) < σ ∨ shearBinQuartic u A j b ∈ quarticNonfloorSet) →
            ∀ y ∈ Ioo (0 : ℝ) (Y * r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F, θ)) →
      let μ := law ((3 + h) + 1) (2 * d)
      (∫⁻ y in Ioo (0 : ℝ) (Y * r^4), μ (separatedShellFailure K c B r R' y V' S (2 * l) N)) ≤
        ENNReal.ofReal (D * r^32) +
          (((3 + h) + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v * (r ^ (6 + 4 * h) * l ^ h / l ^ 3)))⁻¹ *
            ∫⁻ z, g z ∂μ.prod volume := by
  obtain ⟨Z, C₀, v, δ, τ, R, t, H, J, M, Q, V, hZ, hC₀, hv, hδ, hτ, hR, ht, hH, hJ, hM,
    hQ, hV, Hshell⟩ := stopped_shell_height_mean h d hd hK hc hB
  obtain ⟨W, C₁, hW, hC₁, Hbins⟩ := sampled_true_quartic_bins ht hM.le hV
  let W' := max 1 W
  have hW' : 0 < W' := zero_lt_one.trans_le (le_max_left ..)
  let Z' := max Z (Z^2)
  obtain ⟨B₀, ε, D, _, hε, hD, Hsmall⟩ := small_quartic_shell_height h d (by omega) (c := c) hδ hR ht
    hH hJ hM.le hQ.le (W := 5 * W') (by positivity) hC₀ hY Z' V
  let V₀ := max (2 * B) (δ ^ 2 / 2 * max (M * B₀) (2 * H ^ 2))
  let T := physicalFlagDomain h Z
  have hT := physicalFlagDomain_compact h Z
  let D' := (((3 + h) + 1 : ℕ) : ℝ) * (volume T).toReal * D / v
  refine ⟨Z, C₀, v, δ, τ, R, t, H, J, M, Q, V, hZ, hC₀, hv, hδ, hτ, hR, ht, hH, hJ, hM,
    hQ, hV, V₀, C₁, min ε (t / 8), D', hC₁, lt_min hε (by positivity), by dsimp [D']; positivity, ?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hσ hS hL hR' hV' hN g hg Hlarge μ
  obtain ⟨b, hb, hbound, hentry⟩ := Hsmall hl hl₁ hr hr₁ (hσ.trans (min_le_left ..))
    volume hT.measurableSet physicalFlagParameters (continuous_physicalFlagParameters h).measurable
    (fun θ hθ ↦ conditionedCharts_frame hZ hθ.2)
  let weight := (((3 + h) + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v * (r ^ (6 + 4 * h) * l ^ h / l ^ 3)))⁻¹
  have hmean := Hshell (R' := R') (V' := V') (N := N) (Y := Y * r^4) hr hl hS
    (fun z ↦ b z + g z) (hb.add hg)
  apply (hmean ?_).trans
  · rw [lintegral_add_left hb, mul_add]
    refine add_le_add ?_ le_rfl
    have H' := mul_le_mul_of_nonneg_left hbound (show 0 ≤ weight from bot_le)
    apply H'.trans_eq
    change weight * (volume T * _) = _
    have hvol : volume T ≠ ⊤ := hT.measure_ne_top
    rw [← ENNReal.ofReal_toReal hvol]
    exact flag_height_cancel h hr hl hv ENNReal.toReal_nonneg hD
  · intro F θ U P a ha p hθ hF hpar hU hPr hla hal hbox res y hy hfail
    have hratio : P.r / a ≤ t / 8 := by
      rw [hPr]
      exact (div_le_div_of_nonneg_left hr.le hl hla).trans (hσ.trans (min_le_right ..))
    by_cases hlow : ‖(movingRealRows (realChartValue res.b) 0).2.2‖ ≤ W' * (P.r / a)
    · obtain ⟨q, hq⟩ := res.analytic_section 0 (mem_ball_self ht)
      have hfour (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) : |directionalCoeff q (realSlice x) 4| ≤ 5 * W' * (r / l) := by
        rw [← sampled_fourth_directional res ht hq]
        apply (binaryQuarticValue_le_five_norm _ x hx).trans
        calc _ ≤ 5 * (W' * (P.r / a)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
             _ ≤ 5 * (W' * (r / l)) := by
               rw [hPr]
               gcongr
             _ = _ := by ring
      obtain hsmall | ⟨k, m, hk, hk', hm, hf⟩ :=
        hentry θ hθ U hpar hU res hPr hla hal hF hbox q hq hfour
      · exact le_add_right ((ENNReal.ofReal_le_ofReal hy.2.le).trans hsmall)
      · exact (hfail ⟨k, m, hk, hk'.trans hy.1.le, hm.trans hN, hf.mono hR' hV'⟩).elim
    · have hpos := (div_pos P.threshold_pos ha).le
      have hcut := (le_mul_of_one_le_left hpos (le_max_left 1 W)).trans_lt (lt_of_not_ge hlow)
      obtain Hlow | ⟨i, m, n, z, hcmp, hsize, hshear, hbin, hz, hup, halt⟩ := Hbins res hratio hl hla hal hL
      · exact (hlow (Hlow.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hpos))).elim
      · subst r
        exact le_add_left (Hlarge hθ hF hpar hU rfl hla hal hbox res i m n z
          hcut hcmp hsize hshear hbin hz hup halt y hy hfail)

/-- The shell bound when the large-chart estimate is given on all dyadic bins. -/
theorem dyadic_quartic_shell_height (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      ∃ V₀ C₁ ε D : ℝ, 0 < C₁ ∧ 0 < ε ∧ 0 ≤ D ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2 * l ≤ 1 → 0 < r → r ≤ 1 / 2 →
        r / l ≤ ε → τ⁻¹ ≤ S → 0 < L → R' ≤ pathRadiusFraction c (3 + h) * r → V₀ ≤ V' →
        3 + 2 * (1 + h)^2 + ((3 + h) - 2) ≤ N →
      ∀ g : Form ((3 + h) + 1) (2 * d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g →
      (∀ {F : Form ((3 + h) + 1) (2 * d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3 + h)}
        {P : StoppingInput (3 + h)} {a : ℝ} {ha : 0 < a},
        let p := physicalFlagParameters θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ max Z (Z^2) → p = (frameParameters p.1 U).1 →
        ‖frameParameters p.1 U‖ ≤ max Z (Z^2) → P.r = r → l ≤ a → a ≤ 2 * l →
        (∀ i : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p.1 U F
          (derivativeSlotEmbedding (by omega) i)| ≤ C₀ * jetWidth r a (slotKind i)) →
        ∀ T : SampledPlanarResidual F p.1 U P a δ ha hδ c B R t H J M Q V,
          let q := (movingRealRows (realChartValue T.b) 0).2.2
          ∀ (i : Fin 5) (m n z : ℤ),
            let u := realQuarticAxisRow q (quarticTestAxis i)
            let A := (2 : ℝ)^m
            let j := (2 : ℝ)^n
            let b := j * z
            let σ := r / (a * j) / (Real.sqrt A * j^2)
            ‖q‖ / 200 ≤ u 0 → u 0 ≤ C₁ * ‖q‖ → |depressionShear u| ≤ C₁ →
            SignedQuarticBin u (signedWidthFloor L (r / l)) m n z → |(z : ℝ)| ≤ C₁ / j + 1 →
            σ ≤ 1 / L → (1 / (16 * L) < σ ∨ shearBinQuartic u A j b ∈ quarticNonfloorSet) →
            ∀ y ∈ Ioo (0 : ℝ) (Y * r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F, θ)) →
      let μ := law ((3 + h) + 1) (2 * d)
      (∫⁻ y in Ioo (0 : ℝ) (Y * r^4), μ (separatedShellFailure K c B r R' y V' S (2 * l) N)) ≤
        ENNReal.ofReal (D * r^32) +
          (((3 + h) + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v * (r ^ (6 + 4 * h) * l ^ h / l ^ 3)))⁻¹ *
            ∫⁻ z, g z ∂μ.prod volume := by
  obtain ⟨Z, C₀, v, δ, τ, R, t, H, J, M, Q, V, hZ, hC₀, hv, hδ, hτ, hR, ht, hH, hJ, hM, hQ, hV,
    V₀, C₁, ε, D, hC₁, hε, hD, hmean⟩ := dyadic_quartic_shell_height_above_cutoff h d hd hK hc hB hY
  refine ⟨Z, C₀, v, δ, τ, R, t, H, J, M, Q, V, hZ, hC₀, hv, hδ, hτ, hR, ht, hH, hJ, hM, hQ, hV,
    V₀, C₁, ε, D, hC₁, hε, hD, ?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hσ hS hL hR' hV' hN g hg hlarge μ
  apply hmean hl hl₁ hr hr₁ hσ hS hL hR' hV' hN g hg
  intro F θ U P a ha p hθ hF hpar hU hPr hla hal hbox S' q i m n z u A j b t₀ _hcut
  exact hlarge hθ hF hpar hU hPr hla hal hbox S' i m n z

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
