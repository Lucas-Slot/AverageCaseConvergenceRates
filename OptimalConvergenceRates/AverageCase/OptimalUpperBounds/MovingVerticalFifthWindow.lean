import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledVerticalFifthWindow

/-! A measurable window for the physical mixed fifth derivative over an
arbitrary family of affine frames, with its shell volume and sample inclusion. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem moving_vertical_fifth_window (h d : ℕ) (hd : 2 ≤ d) {δ c B R t H J M Q V G Z C₀ A₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ Df : ℝ, 0 < η ∧ 0 ≤ Df ∧
    ∀ {l r j A height : ℝ}, 0 < l → (hr : 0 < r) → r ≤ 1 → (hj : 0 < j) → 0 < A → 0 < height →
    r ≤ height → Real.sqrt A*j^2 ≤ height → Real.sqrt A*j^2 ≤ A₀ → r/l ≤ η →
    ∀ e : ℝ, 1+j+|e| ≤ G → ∀ {Θ : Type} [MeasurableSpace Θ] (p : Θ → AffineParameters (3+h)), Measurable p →
    ∃ W : Set (Θ × (slopeJetRemainder (by omega : 4 ≤ 2*d) (softFlagEmbedding h) → ℝ)), MeasurableSet W ∧
      (∀ θ, volume ((fun z ↦ (θ,z)) ⁻¹' W) ≤ ENNReal.ofReal (Df*r^(4+4*h)*l^(11+h)*height*(1+|Real.log r|))) ∧
      ∀ θ, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → a ≤ 1 → ‖F‖ ≤ Z → (r/a)/(Real.sqrt A*j^3) ≤ η →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
        leading.val ≤ q 0 → ‖q‖ ≤ 24 → ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 3+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
          (θ,(slopeNonlinearBlocks (by all_goals omega : 4 ≤ 2*d) (p θ).1 U F).2) ∈ W := by
  classical
  let hd' : 4 ≤ 2*d := by omega
  obtain ⟨η,Vf,D,Bf,Kf,hη,hD,hBf,hKf,Hraw⟩ :=
    sampled_vertical_fifth_window h d hd (c := c) (B := B) (H := H) hδ hR ht hJ hM hQ hV hG hZ hC₀ hA₀ leading
  let Cflag := (2*Kf)^Fintype.card {i // i ∉ range (retainedFlagEmbedding (h := h) hd')}*
    (2*(4*C₀))^Fintype.card (MixedComplementFlagSlot h)
  let Df := (4*(max 1 Bf)^2)*((1+8*C₀)*(D+1))*Cflag
  have hDf : 0 ≤ Df := by dsimp only [Df,Cflag]; positivity
  refine ⟨η,Vf,Df,hη,hDf,?_⟩
  intro l r j A height hl hr hr₁ hj hA hheight hrw htol hscale hσ e he Θ _ p hp
  let Y₀ := retainedFlagWindow h hd' r l (4*C₀) Kf
  let win (θ : Θ) := verticalFifthRemainder hd' (affineRationalDenominator d (p θ)) e
    (1+8*C₀) l Bf ((D+1)*height) Y₀
  let Y : Set (Θ × (slopeJetRemainder hd' (softFlagEmbedding h) → ℝ)) := {z | z.2 ∈ win z.1}
  have hden : MeasurableDenominatorCoefficients
      (fun z : Θ × (slopeJetRemainder hd' (softFlagEmbedding h) → ℝ) ↦ affineRationalDenominator d (p z.1)) :=
    fun hv k ↦ measurable_affineDenominator_parabola_coeff d k (hp.comp measurable_fst) hv measurable_const
  have hY : MeasurableSet Y := measurableSet_verticalFifthRemainder_family hd' hden measurable_snd
    _ _ _ _ _ (show MeasurableSet Y₀ from measurableSet_Icc)
  let W := Df*r^(4+4*h)*l^(11+h)*height*(1+|Real.log r|)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hbudget (θ) : volume ((fun z ↦ (θ,z)) ⁻¹' Y) ≤ ENNReal.ofReal W := by
    change volume (win θ) ≤ _
    have hscale : r ≤ (1+8*C₀)*((D+1)*height) := hrw.trans
      ((le_mul_of_one_le_left hheight.le (by linarith only [hD])).trans
        (le_mul_of_one_le_left (by positivity) (by linarith only [hC₀])))
    have hv := verticalFifthRemainder_volume hd' (affineRationalDenominator d (p θ)) e
      (by positivity : 0 < 1+8*C₀) hl hBf.le (by positivity : 0 < (D+1)*height) hr
      hr₁ hscale (show MeasurableSet Y₀ from measurableSet_Icc)
    apply hv.trans_eq
    have hlog : Real.log r⁻¹ = |Real.log r| := by
      rw [Real.log_inv,abs_of_nonpos (Real.log_nonpos hr.le hr₁)]
    rw [hlog,show volume Y₀=_ from retained_flag_window_volume h hd' hr.le hl.le (by positivity) hKf.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [W,Df,Cflag]
    rw [show 11+h=(10+h)+1 by omega,pow_succ]
    ring
  refine ⟨Y,hY,hbudget,?_⟩
  intro θ U hf hU F P a ha S hPr hla hal ha₁ hF hratio hflag q hlead hq R' V' y N hR' hV' hN hy hfail
  subst r
  have hor := Hraw S hj hA e hF hU hl hla hal ha₁
    ((div_le_div_of_nonneg_left P.threshold_pos.le hl hla).trans hσ) he hscale hratio hflag
    hlead hq hR' hV' hN hy hfail
  change (slopeNonlinearBlocks hd' (p θ).1 U F).2 ∈ verticalFifthRemainder hd'
    (affineRationalDenominator d (p θ)) e (1+8*C₀) l Bf ((D+1)*height) Y₀
  rw [(congrArg (affineRationalDenominator d) hf).trans (affineRationalDenominator_frame d (p θ).1 U)]
  exact verticalFifthRemainder_mono_tol hd' (rationalDenominator d (p θ).1 U) e
    (1+8*C₀) l Bf (mul_le_mul (by linarith : D ≤ D+1) htol (by positivity) (by positivity)) Y₀ hor

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
