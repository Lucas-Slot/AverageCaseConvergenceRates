import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedPhysicalRealWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealWindowMajorant
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealWindowBudget

/-! The local certificate and Gaussian height bound at a fixed horizontal restart in
a real-root neighborhood. All Taylor measurements and both center equations refer
to the same sampled form. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

attribute [local irreducible] mixedRealWellHeight signedMixedOutput SampledPlanarResidual.signedWellObservation
  RealWellMeasuredWindow.budgetAtScale RealWellMeasuredWindow.denominatorHeightAtScale
  SampledPlanarResidual.signedProfile microProfile complexMicroProfile movingRealRows

set_option maxHeartbeats 1500000 in
theorem sampled_restarted_real_root_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (hlead : 1 ≤ q₀ 0) (he₀ : e₀ 0^2+e₀ 1^2 = 1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {δ c R t H J M V G Z C₀ D C Xg : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hD : 1 ≤ D) (hC : 0 < C) (hXg : 0 ≤ Xg) :
    ∃ (two : Bool) (κ γ Xv T E b K Bc Rq ε B₀ C₁ K₁ η Dobs : ℝ) (u : ℕ),
      0 < κ ∧ 0 < γ ∧ 0 < Xv ∧ 0 < T ∧ 1 ≤ E ∧ 0 < b ∧ 0 < K ∧ 0 < Bc ∧ 0 < Rq ∧
      0 < ε ∧ 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧ 0 < η ∧ 0 < Dobs ∧
    ∀ {l r j α ℓ θ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → (hj : 0 < j) →
      0 < α → 0 < ℓ → ℓ ≤ 1 → 0 < θ → θ ≤ 1 → ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ η →
      let X := Xg+Xv+1
      r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {Fset : Set Θ},
        MeasurableSet Fset → ∀ A : Θ → AffineParameters (3+h), Measurable A →
        (∀ i ∈ Fset, ∃ U : ChartFrame (3+h), A i = (frameParameters (A i).1 U).1 ∧
          ‖frameParameters (A i).1 U‖ ≤ Z) →
      ∀ (N : ℕ) (x : Fin 2 → ℝ), ‖x‖ ≤ Xg →
      let L := Bc*(N+2 : ℝ)^u
      let W := restartedRealWindow κ γ G C₀ X Xv D E T C L B₀ C₁ K₁ t M ℓ
      W.guardAtScale ℓ r l α j θ →
      ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν Fset *
          W.budgetAtScale (h := h) (d := d) (by omega) two ℓ Dobs δ r l α j θ ∧
        ∀ i ∈ Fset, ∀ U : ChartFrame (3+h), A i = (frameParameters (A i).1 U).1 →
          ‖frameParameters (A i).1 U‖ ≤ Z →
          ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
            (S : SampledPlanarResidual F (A i).1 U P a δ ha hδ c B R t H J M Q V),
          P.r = r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
          let σ := r/a
          let ρ := r/(a*j)
          let τ := C*(r/a)/(Real.sqrt (α^2)*j^3)
          let s := ℓ*τ
          σ ≤ 1 → σ ≤ t/4 → J*σ^2 ≤ min R (t/8)/4 → ρ ≤ 1 → ρ*G*X ≤ t/2 → s ≤ ε →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (A i).1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          let F₀ := S.signedProfile hr hj (α^2) e
          let f := microProfile (realChartValue F₀) x ℓ
          ∀ P₀ : TaylorParent 2, P₀.f = F₀ → X ≤ (P₀.L : ℝ)/2 →
            1/(P₀.L : ℝ)^2 ≤ D*τ^2 → P₀.K/(P₀.L : ℝ)^2 ≤ D*τ^2 →
            (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*s →
            (∀ y : Fin 2 → ℝ, ‖y‖ ≤ Xv → ‖(movingRealRows f y).2.2-q₀‖ < Rq) →
          let F₁ := complexMicroProfile F₀ x ℓ
          let amp := δ^2/2*(α^2*r^4*ℓ^4)
          chartCertificate F₁ 8 (L*(3/4)^(N+3))
            (max (L*(384*9^(N+4))) (1296*((K+1)*(b/s)^4))) (8*(N+5)+1) ∨
          ∃ y ≥ 0, ∃ k ≤ 15, y ≤ W.heightBound*s^2 ∧ LocalSquareFactors F₁ 8 y W.heightBound k ∧
            ENNReal.ofReal (j⁻¹^2*amp)*ENNReal.ofReal y ≤ g (F,i) := by
  obtain ⟨two,κ,γ,Xv,w,T,E,b,K,Bc,Rq,ε,u,hκ,hγ,hXv,hT,hE,hb,hK,hBc,hRq,hε,hw,hw₁,Hroot⟩ :=
    horizontal_restart_real_root_bounds hD he₀ hz hn hfour
  let X := Xg+Xv+1
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hG₀ := zero_le_one.trans hG
  obtain ⟨B₀,C₁,K₁,hB₀,hC₁,hK₁,Hwin⟩ :=
    sampled_restarted_real_window (c := c) h d hd hR ht hJ hM hV hG₀ hZ hC₀ hδ
  obtain ⟨η,Dobs,hη,hDobs,Hmean⟩ :=
    sampled_restarted_real_window_mean h d (by omega) (c := c) hδ hR ht hH hJ hM hX Z V
  refine ⟨two,κ,γ,Xv,T,E,b,K,Bc,min Rq (1/2),ε,B₀,C₁,K₁,η,Dobs,u,hκ,hγ,hXv,hT,hE,hb,hK,hBc,
    lt_min hRq (by norm_num),hε,hB₀,hC₁,hK₁,hη,hDobs,?_⟩
  intro l r j α ℓ θ hl hl₁ hr hr₁ hj hα hℓ hℓ₁ hθ hθ₁ e he hσobs _ hsc Θ _ ν _ Fset hFset A hA hframe
    N x hx L W hguard
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hD₀ := zero_le_one.trans hD
  have hW : W.positive := restartedRealWindow_positive hγ hG₀ hC₀ hX hXv.le hD₀ (zero_le_one.trans hE)
    hT.le hC hL hB₀.le hC₁ hK₁.le ht hM
  have hspan : ‖x‖+ℓ*Xv < X := by
    have hh := mul_le_of_le_one_left hXv.le hℓ₁
    dsimp only [X]; linarith only [hx,hh]
  obtain ⟨g,hg,hvol,Hg⟩ := Hmean hl hl₁ hr hr₁ hj hα hℓ hθ hθ₁ e hσobs hsc ν hFset A hA hframe
    two W x hW hguard hspan.le
  refine ⟨g,hg,hvol,?_⟩
  intro i hi U hAi hU F P a B Q ha S hPr hla hal hF σ ρ τ s hσ hσt hsep hρ hρX hs hbox F₀ f
    P₀ hP₀ hPL hrad htail hjets hfive hnear F₁ amp
  subst r
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hxP := hx.trans ((by dsimp only [X]; linarith only [hXv] : Xg ≤ X).trans hPL)
  have hfi : microProfile (realChartValue P₀.f) x ℓ = f := by rw [hP₀]
  obtain ⟨V₁,hV₁,axes,v,hangle,hdepth⟩ := Hroot P₀ x hℓ hτ hs hxP hrad htail (hfi.symm ▸ hjets)
    (hfi.symm ▸ hfive) (by rw [hfi]; exact (hnear 0 (by simpa using hXv.le)).trans_le (min_le_left ..))
  have hid : V₁.f = F₁ := hV₁.trans (congrArg (fun F ↦ complexMicroProfile F x ℓ) hP₀)
  have hreal : realChartValue V₁.f = f := by rw [hid,realChartValue_complexMicroProfile]
  let z := v.point
  have hzX : ‖z‖ ≤ Xv := by linarith only [v.inside]
  have hxy : ‖x+ℓ • z‖ < X := by
    apply (norm_add_le ..).trans_lt
    rw [norm_smul,Real.norm_of_nonneg hℓ.le]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hzX hℓ.le) _).trans_lt hspan
  have hlead' : 1/2 ≤ |(movingRealRows (realChartValue V₁.f) z).2.2 0| := by
    rw [hreal]
    have hrow := (norm_le_pi_norm ((movingRealRows f z).2.2-q₀) 0).trans_lt
      ((hnear z hzX).trans_le (min_le_right ..))
    change |(movingRealRows f z).2.2 0-q₀ 0| < 1/2 at hrow
    exact (by linarith only [(abs_lt.mp hrow).1,hlead] : 1/2 ≤ (movingRealRows f z).2.2 0).trans (le_abs_self _)
  rcases hdepth N with hsmall | ⟨_,i₀,_,_,hrows,h₅,hweighted⟩
  · exact Or.inl (hid ▸ hsmall)
  right
  let rr := transverseWorkingRadius (2*8^6*E) (κ/4) (2*(8+Xv))
  let Y := transverseWeightCost (2*8^6*E) (κ/4) (2*(8+Xv)) L
  have hY : 0 ≤ Y := sq_nonneg _
  let dir := movingRealAxis (realChartValue V₁.f) (axes i₀) κ w z
  let m := measuredTransverseMinimum dir (movingRealRows (realChartValue V₁.f) z) rr
  let val := Y*s^3/max s |m|
  obtain ⟨y,k,hy,hy',hk,hfactors⟩ := hweighted
  have hyval : y ≤ val := hy'
  have hbound : Y ≤ W.heightBound := by change Y ≤ 2*Y; linarith only [hY]
  have hs₀ : 0 < s := mul_pos hℓ hτ
  have hval : val ≤ Y*s^2 := by
    apply (div_le_iff₀ (lt_of_lt_of_le hs₀ (le_max_left ..))).mpr
    calc Y*s^3 = Y*s^2*s := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left ..) (mul_nonneg hY (sq_nonneg _))
  refine ⟨y,hy,k,hk,hyval.trans (hval.trans (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))),
    (hid ▸ hfactors).mono le_rfl hbound,?_⟩
  have hdisc := Hg i hi U hAi hU S rfl hla hal
  apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hyval) bot_le).trans
  apply hdisc
  apply W.selected_disk_at_scale (by omega) two (rationalDenominator d (A i).1 U) δ e hr hl ⟨hla,hal⟩ hα hj hℓ hW
    (fun y ↦ S.signedWellObservation (by omega) hj (α^2) e ℓ x y) v.inside (ENNReal.ofReal val)
  have hwin := Hwin S hF hU hl hla hal (hal.trans hl₁)
    hσ hσt hsep hbox
    hj (sq_pos_of_pos hα) hℓ e P₀ x X D C hP₀ he hℓ₁ hX hD₀ hC hPL
    hρ hρX htail (κ := κ) (w := w) (Xv := Xv) (E := E) (T := T) (γ := γ/8)
    (Y := Y) (RR := rr) (W := L) (two := two) (e := axes)
  dsimp only at hwin
  change realChartValue V₁.f = microProfile (realChartValue (S.signedProfile P.threshold_pos hj (α^2) e)) x ℓ at hreal
  rw [← hreal] at hwin
  have H := hwin v i₀ hκ hw hw₁ hL hY hxy (fun ht' ↦ hangle ht' i₀)
    hlead' hrows h₅
  have hscale : C*ℓ*P.r/(a*α*j^3) = ℓ*(C*(P.r/a)/(Real.sqrt (α^2)*j^3)) := by
    rw [Real.sqrt_sq hα.le]; ring
  simpa only [W,restartedRealWindow,hscale,mul_assoc C₁] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
