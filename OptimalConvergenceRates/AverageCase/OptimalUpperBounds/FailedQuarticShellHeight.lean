import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedDyadicShellHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts

/-! The separated-shell integral after removing the positive squarefree neighborhoods. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem failed_quartic_shell_height (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z Z' C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 < Z' ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      (∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
        let p := rotatedFlagParameters h i θ
        p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') ∧
      ∃ G A₀ ε D : ℝ, 1 ≤ G ∧ 0 < A₀ ∧ 0 < ε ∧ 0 ≤ D ∧
      ∀ W : (Fin 5 → ℝ) → Set (Fin 5 → ℝ),
        (∀ p ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue p x y) →
          ¬IsFourthPowerQuartic p → RealRootOrPositiveSquare p → ∃ Rq > 0, ball p Rq ⊆ W p) →
      ∃ (I : Finset quarticNonfloorSet) (L₀ V₀ : ℝ), 0 < L₀ ∧
        (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
          RealRootOrPositiveSquare p.val) ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
        r/l ≤ ε → τ⁻¹ ≤ S → L₀ ≤ L → 800*L^2*(r/l) ≤ 1 → R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 6+2*(1+h)^2+((3+h)-2) ≤ N →
      ∀ g : Fin 5 → Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, (∀ i, Measurable (g i)) →
      (∀ (i : Fin 5) {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
        {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
        let p := rotatedFlagParameters h i θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → p = (frameParameters p.1 U).1 → ‖frameParameters p.1 U‖ ≤ Z' →
        P.r = r → l ≤ a → a ≤ 2*l →
        (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p.1 U F
          (derivativeSlotEmbedding (by omega) s)| ≤ C₀*jetWidth r a (slotKind s)) →
        ∀ T : SampledPlanarResidual F p.1 U P a δ ha hδ c B R t H J M Q V, ∀ (m n z : ℤ),
          let A := (2 : ℝ)^m
          let j := (2 : ℝ)^n
          let e := j*z
          let ρ := r/(a*j)/(Real.sqrt A*j^2)
          let raw := (movingRealRows (realChartValue T.b) 0).2.2
          let q := (movingRealRows (realChartValue (T.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2 : ℝ)^(m-2)) e)) 0).2.2
          (r/l)/800 ≤ A → A ≤ A₀ → 1+j+|e| ≤ G →
          SignedQuarticBin ((4 : ℝ) • raw) (signedWidthFloor L (r/l)) m n z →
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/L → (1/(16*L) < ρ ∨ ∃ p ∈ I, q ∈ W p.val) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal (D*r^32) +
          (((3+h)+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v*(r^(6+4*h)*l^h/l^3)))⁻¹ *
            ∑ i, ∫⁻ z, g i z ∂μ.prod volume := by
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,V₁,G,A₀,ε,D,hG,hA₀,hε,hD,hshell⟩ := rotated_dyadic_shell_height h d hd hK hc hB hY
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,G,A₀,ε,D,hG,hA₀,hε,hD,?_⟩
  intro W hW
  obtain ⟨I,κ,V₂,hκ,hI,hcenters⟩ :=
    finite_failed_signed_charts (B := B) (H := H) hM.le ht hQ.le hG hA₀ hδ W hW
  refine ⟨I,2*κ,max V₁ V₂,by positivity,hI,?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hε' hS hL' hwidth hR' hV' hN g hg hlarge
  have hL : 0 < L := (show 0 < 2*κ by positivity).trans_le hL'
  apply hshell hl hl₁ hr hr₁ hε' hS hL hwidth hR' ((le_max_left ..).trans hV') (by omega) g hg
  intro i F θ U P a ha p hθ hF hp hU hPr hla hal hbox T m n z A j e ρ raw q
    hlo hhi he hbin hfirst hsecond hnorm hρ hcase y hy hfail
  apply hlarge i hθ hF hp hU hPr hla hal hbox T m n z hlo hhi he hbin hfirst hsecond hnorm hρ _ y hy hfail
  rcases hcase with hfloor | hnonfloor
  · exact Or.inl hfloor
  · have hA : 0 < A := by dsimp [A]; positivity
    have hj : 0 < j := by dsimp [j]; positivity
    have hpow : (2 : ℝ)^(m-2) = A/4 := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [A]
    have hsqrt : Real.sqrt ((2 : ℝ)^(m-2)) = Real.sqrt A/2 := by
      rw [hpow,Real.sqrt_div hA.le]
      norm_num
    have hβ : (r/a)/(Real.sqrt ((2 : ℝ)^(m-2))*j^3) ≤ 1/κ := calc
      (r/a)/(Real.sqrt ((2 : ℝ)^(m-2))*j^3) = 2*ρ := by
        rw [hsqrt]
        dsimp only [ρ]
        field_simp <;> ring
      _ ≤ 2*(1/L) := by gcongr
      _ = 2/L := by ring
      _ ≤ _ := (div_le_div_iff₀ hL hκ).mpr (by linarith only [hL'])
    have hA' : (2 : ℝ)^(m-2) ≤ A₀ := by rw [hpow]; linarith only [hA,hhi]
    rcases hcenters T hr hj (by positivity : 0 < (2 : ℝ)^(m-2)) e hPr (hal.trans hl₁)
        (hr₁.trans (by norm_num)) hA' he hβ hnonfloor with hnear | ⟨w,k,hw,hw',hk,hf⟩
    · exact Or.inr hnear
    · exact (hfail ⟨w,k,hw,hw'.trans hy.1.le,hk.trans hN,
        hf.mono hR' ((le_max_right ..).trans hV')⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
