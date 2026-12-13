import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalBin

/-! Gaussian probability of an actual failed narrow bin, with both slopes and
all twelve Taylor coefficients observed at a grid point of the same form. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem horizontal_restart_observation_scale {r a l A A₀ j e G X L η : ℝ} (hr : 0 < r)
    (hl : 0 < l) (ha : 0 < a) (hal : a ≤ 2*l) (hA : 0 < A) (hA₀ : A ≤ A₀)
    (hj : 0 < j) (hj₁ : j ≤ 1) (he : 1+j+|e| ≤ G) (hX : 0 ≤ X) (hL : 0 < L)
    (hη : 0 < η) (hcut : 2*Real.sqrt A₀*G*(X+5)/η ≤ L)
    (hρ : r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L) :
    r/l ≤ η ∧ r/(l*j)*(1+j+|e|)*(X+5) ≤ η := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have H : r/(l*j) = (a/l*(r/(a*j)/(Real.sqrt A*j^2)))*(Real.sqrt A*j^2) := by
    field_simp
  have hab : a/l ≤ 2 := (div_le_iff₀ hl).mpr hal
  have hs₀ : Real.sqrt A*j^2 ≤ Real.sqrt A₀ :=
    (mul_le_of_le_one_right hs.le (pow_le_one₀ hj.le hj₁)).trans (Real.sqrt_le_sqrt hA₀)
  have hc : r/(l*j) ≤ 2*(1/L)*Real.sqrt A₀ := H.le.trans
    (mul_le_mul (mul_le_mul hab hρ (by positivity) (by norm_num)) hs₀ (by positivity) (by positivity))
  have hg : 1 ≤ 1+j+|e| := by linarith only [hj,abs_nonneg e]
  have hsc : r/(l*j)*(1+j+|e|)*(X+5) ≤ η := by
    calc _ ≤ (2*(1/L)*Real.sqrt A₀)*G*(X+5) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hc he (by linarith only [hg]) (by positivity)) (by linarith)
         _ = (2*Real.sqrt A₀*G*(X+5))/L := by ring
         _ ≤ η := (div_le_iff₀ hL).mpr (by linarith only [(div_le_iff₀ hη).mp hcut])
  refine ⟨?_,hsc⟩
  calc r/l = r/(l*j)*j := by field_simp
       _ ≤ r/(l*j) := mul_le_of_le_one_right (by positivity) hj₁
       _ ≤ r/(l*j)*(1+j+|e|) := le_mul_of_one_le_right (by positivity) hg
       _ ≤ r/(l*j)*(1+j+|e|)*(X+5) := le_mul_of_one_le_right (by positivity) (by linarith)
       _ ≤ η := hsc

/-- At the original target height, failure of a sufficiently narrow rotated bin
lies in a measurable set of probability at most a constant times
`r^(20+4h) l^(11+h) A^14 j^35` per unit flag-sampling volume. -/
theorem narrow_horizontal_bin_probability (h d : ℕ) (hd : 4 ≤ 2*d)
    {δ c B R t H J M Q V G A₀ C₀ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G)
    (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (Z : ℝ) :
    ∃ L₀ V₀ j₀ D : ℝ, 1 ≤ L₀ ∧ 0 < j₀ ∧ 0 ≤ D ∧
    ∀ {l r L : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → L₀ ≤ L →
    ∀ m n z : ℤ,
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
      ∀ p : Θ → AffineParameters (3+h), Measurable p →
      (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
      ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
        (law ((3+h)+1) (2*d)).prod ν E ≤ ν T*ENNReal.ofReal (D*r^(20+4*h)*l^(11+h)*A^14*j^35) ∧
        ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
        ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
          (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
          P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → 1 ≤ q 0 → ‖q‖ ≤ 24 →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
            4+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N → (F,θ) ∈ E := by
  obtain ⟨L₁,V₀,X,b,j₁,hL₁,hX,hb,hj₁,Hrestart⟩ :=
    narrow_horizontal_bin_restart (B := B) (H := H) hM ht hQ hG hA₀ hδ (N := 0) le_rfl
  obtain ⟨η,D,hη,hD,Hprob⟩ :=
    horizontal_restart_probability h d hd (c := c) hδ hR ht hH hJ hM hX.le hC₀ hb.le Z V
  let L₀ := max L₁ (2*Real.sqrt A₀*G*(X+5)/η)
  refine ⟨L₀,V₀,min j₁ 1,D,hL₁.trans (le_max_left ..),lt_min hj₁ zero_lt_one,hD,?_⟩
  intro l r L hl hl₁ hr hr₁ hL m n z A j e hAc hjc he Θ _ ν _ T hT p hp hframe
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  have hj' := hjc.trans (min_le_right ..)
  let A' := (2:ℝ)^(m-2)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hscale {a : ℝ} (ha : 0 < a) (hal : a ≤ 2*l) (hρ : r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L) :=
    horizontal_restart_observation_scale hr hl ha hal hA hAc hj hj' he hX.le
      (zero_lt_one.trans_le (hL₁.trans ((le_max_left ..).trans hL))) hη ((le_max_right ..).trans hL) hρ
  by_cases hgeo : r/l ≤ η ∧ r/(l*j)*(1+j+|e|)*(X+5) ≤ η
  · obtain ⟨E,hE,hvol,hsource⟩ := Hprob hl hl₁ hr hr₁ hj hj' hA' hj e hgeo.1 hgeo.2 ν hT p hp hframe
    refine ⟨E,hE,?_,?_⟩
    · apply hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le)
      have hA'le : A' ≤ A := by
        rw [show A'=(2:ℝ)^m/(2:ℝ)^2 from zpow_sub₀ (by norm_num) _ _]
        exact div_le_self hA.le (by norm_num)
      calc _ ≤ D*r^(20+4*h)*l^(11+h)*A^14*j^19*j^16 := by gcongr
           _ = _ := by ring
    · intro θ hθ U hf hZ F P a ha S hPr hla hal hF hflag q hρ hlead hq R' V' y N hR' hV' hN hy hfail
      obtain ⟨g,hg,hgX,Hg⟩ := Hrestart S hr m n z hPr (hal.trans hl₁) hAc he
        ((le_max_left ..).trans hL) hρ (hjc.trans (min_le_left ..)) hlead hq hR' hV' hN hy hfail
        (show j ≤ j from le_rfl) hj'
      exact hsource θ hθ U hf hZ S hPr hla hal hF hflag g hg hgX (Hg 0 (by simp)).1
  · refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
    intro θ hθ U hf hZ F P a ha S hPr hla hal hF hflag q hρ
    exact (hgeo (hscale ha hal hρ)).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
