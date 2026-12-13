import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalGrowthBinProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalRestartBinMean

/-! The improved restart height, exceptional slope area and mixed fifth
constraint give the sharp shell budget on all sufficiently narrow floor bins. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 650000 in
theorem narrow_horizontal_growth_bin_mean (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G A₀ C₀ Z : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G)
    (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V) (Z' : ℝ) (hZ' : 0 ≤ Z')
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ L₀ V₀ j₀ D : ℝ, 1 ≤ L₀ ∧ 0 < j₀ ∧ 0 ≤ D ∧
    ∀ {l r L P₀ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → L₀ ≤ L →
      0 ≤ P₀ → ∀ (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(D*P₀*(1+|Real.log r|)))) ∧
        ∀ {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
          {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
          let x := rotatedFlagParameters h i θ
          θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → x = (frameParameters x.1 U).1 → ‖frameParameters x.1 U‖ ≤ Z' →
          P.r=r → l ≤ a → a ≤ 2*l →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) x.1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          ∀ S : SampledPlanarResidual F x.1 U P a δ ha hδ c B R t H J M Q V,
          let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          A ≤ A₀ → 1+j+|e| ≤ G → r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → 1 ≤ q 0 → ‖q‖ ≤ 24 →
          j ≤ j₀ → A^14*j^34*(Real.sqrt A*j^2) ≤ (r/l)^12*P₀ →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
            327+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y →
            ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  obtain ⟨L₁,V₁,j₁,D,hL₁,hj₁,hD,Hprob⟩ :=
    narrow_horizontal_growth_bin_probability h d hd (c := c) (B := B) hδ hR ht hH hJ hM hQ hG hA₀ hC₀ Z' hV hZ'
  obtain ⟨C,V₂,j₂,L₂,hC,hj₂,hL₂,Hcap⟩ := narrow_horizontal_restarted_height (B := B) (H := H) hM ht hQ hG hA₀ hδ
  let T := physicalFlagDomain h Z
  let v := (volume T).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hc := physicalFlagDomain_compact h Z
  refine ⟨max L₁ L₂,max V₁ V₂,min j₁ j₂,v*D*C,hL₁.trans (le_max_left ..),lt_min hj₁ hj₂,by positivity,?_⟩
  intro l r L P₀ hl hl₁ hr hr₁ hrl hL hP i m n z A j e
  let σ := r/l
  let w := Real.sqrt A*j^2
  have hσ : 0 < σ := div_pos hr hl
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  let Y := C*σ*w
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg hC.le hσ.le) hw
  by_cases ok : A ≤ A₀ ∧ 1+j+|e| ≤ G ∧ j ≤ min j₁ j₂ ∧ A^14*j^34*w ≤ σ^12*P₀
  · obtain ⟨E,hE,hvol,hfail⟩ := Hprob hl hl₁ hr hr₁ hrl ((le_max_left ..).trans hL) m n z
      ok.1 (ok.2.2.1.trans (min_le_left ..)) ok.2.1 volume hc.measurableSet
      (rotatedFlagParameters h i) (measurable_rotatedFlagParameters h i) (hframes i)
    let g := E.indicator (fun _ ↦ ENNReal.ofReal (Y*r^4))
    refine ⟨g,measurable_const.indicator hE,?_,?_⟩
    · have hpay : A^14*j^34*σ*Y ≤ σ^14*(C*P₀) := by
        calc _ = (A^14*j^34*w)*(C*σ^2) := by dsimp only [Y]; ring
             _ ≤ (σ^12*P₀)*(C*σ^2) := mul_le_mul_of_nonneg_right ok.2.2.2 (by positivity)
             _ = _ := by ring
      rw [show (∫⁻ x, g x ∂(law ((3+h)+1) (2*d)).prod volume) = _
        from lintegral_indicator_const hE (ENNReal.ofReal (Y*r^4))]
      apply (mul_le_mul_of_nonneg_left hvol bot_le).trans
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
      apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (narrow_bin_height_scale h hr hl hj hD hpay)) bot_le).trans_eq
      rw [← ENNReal.ofReal_toReal hc.measure_ne_top,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      dsimp only [v,T]
      ring
    · intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hA he hρ hlead hq hj' _ R' V' y N hR' hV' hN hy hf
      have hin := hfail θ hθ U hx hU S hPr hla hal hF hbox hρ hlead hq hR' ((le_max_left ..).trans hV') hN hy hf
      have hcap := Hcap S hr m n z hPr (hrl.trans hla) (hal.trans hl₁) hA he ((le_max_right ..).trans hL)
        hρ (hj'.trans (min_le_right ..)) hlead hq (N := N) hR' ((le_max_right ..).trans hV') (by omega)
      have hyb : y ≤ Y*r^4 := by
        apply (lt_of_not_ge (fun hh ↦ hf (hcap.mono hh))).le.trans
        calc C*r^4*(r/a)*w = (C*r^4*w)*(r/a) := by ring
             _ ≤ (C*r^4*w)*σ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le hl hla) (by positivity)
             _ = _ := by dsimp only [Y]; ring
      change ENNReal.ofReal y ≤ E.indicator (fun _ ↦ ENNReal.ofReal (Y*r^4)) (F,θ)
      rw [indicator_of_mem hin]
      exact ENNReal.ofReal_le_ofReal hyb
  · refine ⟨0,measurable_zero,by simp,?_⟩
    intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hA he hρ hlead hq hj' hpay
    exact (ok ⟨hA,he,hj',hpay⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
