import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinBudget
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRootNeighborhoodMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSampledQuarticRow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds

/-! A measurable majorant for the physical failure height in an actual real-root bin. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem signed_real_well_fourth {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V) {r j A : ℝ}
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    let q := (movingRealRows (realChartValue (S.signedProfile hr hj A b)) 0).2.2
    1 ≤ q 0 → ‖q‖ ≤ 24 →
    A ≤ |(movingRealRows (realChartValue S.b) 0).2.2 0| ∧
      ∃ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
        HasFPowerSeriesAt (S.signedProfile hr hj A b) v 0 ∧
        ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ 120 := by
  intro q hq hnorm
  constructor
  · have hh := S.signed_quartic_row hr hj hA b ht
    have H := hq
    dsimp only [q] at H
    rw [hh] at H
    simp [shearBinQuartic,quarticShear] at H
    have hraw : A ≤ (movingRealRows (realChartValue S.b) 0).2.2 0 := by
      simpa only [one_mul] using (le_div_iff₀ hA).mp H
    exact hraw.trans (le_abs_self _)
  obtain ⟨v,hv,_,hfour⟩ := S.signed_bin_fourth_bounds hr hj hA b hM ht hq hnorm
  exact ⟨v,hv,hfour⟩

/-- A fixed coefficient neighborhood works for every cutoff degree and every
bounded sampler. The degree costs are polynomial, except for the allowed geometric
growth of the factor norms. The residual width cost is explicit. -/
theorem real_root_bin_failure_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (he : e₀ 0^2+e₀ 1^2=1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1)=0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {R t H J M V G Z C₀ c δ Q α₀ B : ℝ} (hR : 0 < R) (ht : 0 < t) (hH : 0 < H)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hα₀ : 0 < α₀) (hB : 0 ≤ B) :
    ∃ (Rq E D : ℝ) (u v : ℕ), 0 < Rq ∧ 0 < E ∧ 0 < D ∧
      ∀ (N : ℕ) {r l α j : ℝ}, (hr : 0 < r) → r ≤ 1/2 → 0 < l → 2*l ≤ 1 →
      (hj : 0 < j) → 0 < α → α ≤ α₀ → ∀ e : ℝ, 1+j+|e| ≤ G → r/(l*α*j^3) ≤ E/(N+2:ℝ)^u →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ},
        MeasurableSet T → ∀ p : Θ → AffineParameters (3+h), Measurable p →
        (∀ i ∈ T, ∃ U : ChartFrame (3+h), p i = (frameParameters (p i).1 U).1 ∧ ‖frameParameters (p i).1 U‖ ≤ Z) →
      ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
        (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T * ENNReal.ofReal
          (D*(N+2:ℝ)^v*(r^4*(3/4)^(N+3)+(r^(6+4*h)*l^h/l^3)*r^32*(1+|log r|)^2*(1/j)^20)) ∧
        ∀ i ∈ T, ∀ U : ChartFrame (3+h), p i = (frameParameters (p i).1 U).1 → ‖frameParameters (p i).1 U‖ ≤ Z →
        ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
          (S : SampledPlanarResidual F (p i).1 U P a δ ha hδ c B R t H J M Q V),
          P.r = r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p i).1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          let q := (movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2
          1 ≤ q 0 → ‖q‖ ≤ 24 → ‖q-q₀‖ < Rq →
          ∀ {R' V' y : ℝ} {m : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → D*(N+2:ℝ)^v*9^(N+4) ≤ V' →
            8*(N+5)+1+2*(1+h)^2+((3+h)-2) ≤ m → 0 ≤ y →
            ¬chartCertificate P.f R' y V' m → ENNReal.ofReal y ≤ g (F,i) := by
  have hG' := zero_lt_one.trans_le hG
  let Z₀ := α₀*G^2
  have hZ₀ : 0 < Z₀ := by dsimp [Z₀]; positivity
  obtain ⟨two,κ,η,γ,Rq,Bcap,X,T₀,D,V₀,C,ε,K,B₀,C₁,K₁,ηobs,Dobs,u,hκ,hη,hη₁,hγ,hRq,
    hcap,hX,hT₀,hD,hV₀,hC,hε,hK,hB₀,hC₁,hK₁,hηobs,hDobs,hmean⟩ :=
    sampled_real_root_joint_mean h d hd he hz hn hfour (c := c) hR ht hH hJ hM hV hG hZ hC₀ hδ hQ
      hZ₀ (W₄ := 120) (by norm_num)
  obtain ⟨eq,heq,hgeo⟩ := real_well_bin_resolution hR ht hG hJ hX.le hZ₀ hηobs hε
  obtain ⟨ew,d₀,hew,hd₀,hd₀₁,hguard⟩ := real_well_window_guard (κ := κ) (γ := γ) (T₀ := T₀)
    (B₀ := B₀) (K₁ := K₁) (Q := Q) hG hC₀ hX.le hD.le hV₀.le hC hK.le hC₁ ht hM u
  obtain ⟨b,v,hb,hbudget⟩ := real_well_bin_budget (h := h) (by omega : 4 ≤ 2*d) two
    (κ := κ) (γ := γ) (C₀ := C₀) (X := X) (T₀ := T₀) (V₀ := V₀) (K := K) (B₀ := B₀) (C₁ := C₁)
    (K₁ := K₁) (Q := Q) (t := t) (M := M) (Dobs := Dobs) (δ := δ) hG hD.le hC hα₀ hd₀ u
  let tN (N : ℕ) := K*(N+2:ℝ)^u
  let Y (N : ℕ) := transverseWeightCost (2*8^6*V₀) (κ/4) (2*(G*Q+X)) (tN N)
  have htN : CutoffPolynomialBound id tN := (CutoffPolynomialBound.const id K).mul ((CutoffPolynomialBound.degree id).pow u)
  have hYN : CutoffPolynomialBound id Y :=
    transverse_weight_cost_polynomial (2*8^6*V₀) (κ/4) (2*(G*Q+X)) htN
  obtain ⟨bcap,w,hbcap,hfactor⟩ := realWellFactorBound_cutoff (δ := δ) (H := H) hB (sq_nonneg α₀)
    (show 0 ≤ max (M*Bcap) V₀ from hV₀.le.trans (le_max_right ..)) htN hYN
    (fun N ↦ by dsimp only [Y,transverseWeightCost]; positivity)
  let btail := (δ^2/2)*α₀^2*K
  let D' := max btail (max b bcap)
  have hD' : 0 < D' := hb.trans_le ((le_max_left ..).trans (le_max_right ..))
  let v' := u+v+w
  refine ⟨Rq,min eq ew,D',u,v',hRq,lt_min heq hew,hD',?_⟩
  intro N r l α j hr hr₁ hl hl₁ hj hα hα' e he hβ Θ _ ν _ T hT p hp hframe
  have hN₁ : 1 ≤ (N+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hpow : 1 ≤ (N+2:ℝ)^u := one_le_pow₀ hN₁
  have hpeq : r/(l*α*j^3) ≤ eq := hβ.trans ((div_le_self (lt_min heq hew).le hpow).trans (min_le_left ..))
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hαj : α*j^2 ≤ Z₀ := mul_le_mul hα' (pow_le_pow_left₀ hj.le hjG 2) (sq_nonneg _) hα₀.le
  obtain ⟨hσobs,hscale,hgeom⟩ := hgeo hr hl hα hj e he hαj hpeq
  let W := sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
  have hw : W.guard r l α j (d₀*r) := hguard N hr hl (by linarith only [hl₁,hl]) hα hj hjG
    (hβ.trans (div_le_div_of_nonneg_right (min_le_right ..) (by positivity)))
  have hθ : d₀*r ≤ 1 := (mul_le_of_le_one_left hr.le hd₀₁).trans (hr₁.trans (by norm_num))
  obtain ⟨g,hg,hvol,hall⟩ := hmean hr hr₁ hl hl₁ hj hα (mul_pos hd₀ hr) hθ e he hαj hσobs hscale
    ν hT p hp hframe N hw
  let amp := (δ^2/2)*(α₀^2*r^4)*(tN N*(3/4)^(N+3))
  let Eset := (univ : Set (Form ((3+h)+1) (2*d))) ×ˢ T
  let tail := Eset.indicator (fun _ ↦ ENNReal.ofReal amp)
  have htail : Measurable tail := measurable_const.indicator (MeasurableSet.univ.prod hT)
  have hgrow {b' : ℝ} {k : ℕ} (hpos : 0 ≤ b') (hle : b' ≤ D') (hk : k ≤ v') :
      b'*(N+2:ℝ)^k ≤ D'*(N+2:ℝ)^v' :=
    mul_le_mul hle (pow_le_pow_right₀ hN₁ hk) (by positivity) hD'.le
  have hbt : btail*(N+2:ℝ)^u ≤ D'*(N+2:ℝ)^v' :=
    hgrow (by dsimp [btail]; positivity) (le_max_left ..) (by dsimp [v']; omega)
  have hbc : bcap*(N+2:ℝ)^w ≤ D'*(N+2:ℝ)^v' :=
    hgrow hbcap.le ((le_max_right ..).trans (le_max_right ..)) (by dsimp [v']; omega)
  have hbb : b*(N+2:ℝ)^v ≤ D'*(N+2:ℝ)^v' :=
    hgrow hb.le ((le_max_left ..).trans (le_max_right ..)) (by dsimp [v']; omega)
  refine ⟨fun z ↦ tail z + ENNReal.ofReal (j^2)*g z,htail.add (hg.const_mul _),?_,?_⟩
  · have hτ : C*r/(l*α*j^3) ≤ 1 := by simpa only [W,sampledRealWellWindow,mul_one] using hw.1
    have hh := hbudget N hr hl (by linarith only [hl,hl₁]) hα hα' hj hjG hθ hτ
    have hint : (∫⁻ z, tail z ∂(law ((3+h)+1) (2*d)).prod ν) = ENNReal.ofReal amp*ν T := by
      rw [show (∫⁻ z, tail z ∂(law ((3+h)+1) (2*d)).prod ν) = _ from
        lintegral_indicator_const (MeasurableSet.univ.prod hT) (ENNReal.ofReal amp), Measure.prod_prod,
        measure_univ,one_mul]
    rw [lintegral_add_left htail,lintegral_const_mul _ hg,hint,mul_comm (ENNReal.ofReal amp)]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvol bot_le)).trans
    rw [mul_left_comm (ENNReal.ofReal (j^2)) (ν T),← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply (add_le_add le_rfl hh).trans
    rw [← ENNReal.ofReal_add (by dsimp [amp,tN]; positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add]
    apply add_le_add
    · calc amp = (btail*(N+2:ℝ)^u)*(r^4*(3/4)^(N+3)) := by dsimp only [amp,btail,tN]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hbt (by positivity)
    · calc
        _ = (b*(N+2:ℝ)^v)*((r^(6+4*h)*l^h/l^3)*r^32*(1+|log r|)^2*(1/j)^20) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbb (by positivity)
  · intro i hi U hpi hU F P a ha S hPr hla hal hF hbox q hq hnorm hnear R' V' y m hR' hV' hm hy hfail
    subst r
    obtain ⟨hscale₁,hscalet,hsep,hρ,hρX,hsmall⟩ := hgeom hla
    obtain ⟨hlead,z,hz,hfour⟩ := signed_real_well_fourth S P.threshold_pos hj (sq_pos_of_pos hα) e hM ht hq hnorm
    have hdata := hall i hi U hpi hU S rfl hla hal hF hscale₁ hscalet hsep hbox hρ hρX hsmall z hz hfour hlead hnear
    have hb' := (hfactor N).trans ((mul_le_mul_of_nonneg_right hbc (by positivity)).trans hV')
    have hres := S.real_well_failure_height hj (sq_pos_of_pos hα) (hal.trans hl₁) (hr₁.trans (by norm_num))
      (pow_le_pow_left₀ hα.le hα' 2) hV₀.le hK.le hR' hm hy hb' hdata hfail
    have hmem : (F,i) ∈ Eset := ⟨mem_univ _,hi⟩
    simpa only [tail,indicator_of_mem hmem,amp,tN] using hres

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
