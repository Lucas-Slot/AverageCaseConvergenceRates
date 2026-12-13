import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellGrid
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingPhysicalSignedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmallQuarticFlagWindow

/-! Probability of bounded restarted Taylor rows at any mesh point of a signed
Kostlan chart. Both the derivatives and the flag bounds belong to the same
sampled form. Summing the grid costs one power of its width. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem restart_grid_density (n : ℕ) {δ r j A ℓ X b D C : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hC : 0 ≤ C) (hcount : (n : ℝ)*j ≤ 2*X+1) :
    (n : ℝ≥0∞)*(signedJointDensity D δ r j A ℓ *
      (ENNReal.ofReal C*ENNReal.ofReal (ℓ^10*(2*b)^12)*
        ENNReal.ofReal ((2*b)^2))) ≤
    ENNReal.ofReal ((D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*(2*b)^14*(2*X+1))*C*
      r^16*A^14*j^19*ℓ^16) := by
  unfold signedJointDensity
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let K := D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*C*(2*b)^14
  calc
    _ = ((n : ℝ)*j)*(K*r^16*A^14*j^19*ℓ^16) := by
      dsimp only [K]
      ring
    _ ≤ (2*X+1)*(K*r^16*A^14*j^19*ℓ^16) :=
      mul_le_mul_of_nonneg_right hcount (by dsimp only [K]; positivity)
    _ = _ := by dsimp only [K]; ring

private theorem fixed_window_probability {Ω Θ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace W] (μ : Measure Ω) (ν : Measure Θ) [SFinite ν] (ξ : Measure W) [SFinite ξ]
    {T : Set Θ} (hT : MeasurableSet T) (E : Set Ω) (win : Set (Θ × W)) (hwin : MeasurableSet win)
    (θ : Ω → Θ) (obs : Ω → W) (hm : Measurable (fun z ↦ (θ z,obs z))) (κ : ℝ≥0∞)
    {cap : ℝ≥0∞} (hvol : ∀ t ∈ T, ξ ((fun v ↦ (t,v)) ⁻¹' win) ≤ cap)
    (H : ∀ w : Θ × W → ℝ≥0∞, Measurable w →
      (∫⁻ z in E, w (θ z,obs z) ∂μ) ≤ κ * ∫⁻ v, w v ∂(ν.restrict T).prod ξ) :
    μ (E ∩ ((fun z ↦ (θ z,obs z)) ⁻¹' win)) ≤ ν T*(κ*cap) := by
  classical
  let w := win.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hi := H w (measurable_const.indicator hwin)
  have hw : (fun z ↦ w (θ z,obs z)) =
      ((fun z ↦ (θ z,obs z)) ⁻¹' win).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext z
    by_cases hz : (θ z,obs z) ∈ win <;> simp [w,hz]
  rw [hw,lintegral_indicator_const (hwin.preimage hm),one_mul,
    Measure.restrict_apply (hwin.preimage hm),inter_comm] at hi
  apply hi.trans
  dsimp only [w]
  rw [lintegral_indicator_const hwin,one_mul,Measure.prod_apply hwin]
  have hb : (∫⁻ t in T, ξ ((fun v ↦ (t,v)) ⁻¹' win) ∂ν) ≤ cap*ν T :=
    (setLIntegral_mono' hT hvol).trans_eq (setLIntegral_const T cap)
  exact (mul_le_mul_of_nonneg_left hb bot_le).trans_eq (by ac_rfl)

set_option maxHeartbeats 650000 in
/-- A measurable flag-coordinate window may vary with the sampling frame. Its
section volume multiplies the density of the two slopes and twelve Taylor rows. -/
theorem horizontal_restart_flag_probability (h d : ℕ) (hd : 4 ≤ 2*d)
    {δ c R t H J M X b : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hb : 0 ≤ b) (Z V : ℝ) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
    ∀ {l r j A ℓ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → j ≤ 1 → 0 < A → 0 < ℓ → ∀ e : ℝ, r/l ≤ η →
      r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∀ Y : Set (Θ × (slopeJetRemainder hd (softFlagEmbedding h) → ℝ)), MeasurableSet Y →
    ∀ C : ℝ, 0 ≤ C → (∀ θ ∈ T, volume ((fun z ↦ (θ,z)) ⁻¹' Y) ≤ ENNReal.ofReal C) →
    ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
      (law ((3+h)+1) (2*d)).prod ν E ≤
        ν T * ENNReal.ofReal (K*C*r^16*A^14*j^19*ℓ^16) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → (θ,(slopeNonlinearBlocks hd (p θ).1 U F).2) ∈ Y →
        ∀ g ∈ horizontalShellGrid X j, |g| ≤ X →
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) (Pi.single 0 g) ℓ
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ b) → (F,θ) ∈ E := by
  classical
  obtain ⟨B₀,s,R₀,k,η,D,_,_,_,_,hη,hD,Hmean⟩ :=
    moving_physical_signed_height_mean h d hd (c := c) hδ hR ht hH hJ hM hX Z V
  let K := D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*(2*b)^14*(2*X+1)
  refine ⟨min η (t/2),K,lt_min hη (by positivity),by dsimp only [K]; positivity,?_⟩
  intro l r j A ℓ hl hl₁ hr hr₁ hj hj₁ hA hℓ e hσ hsc Θ _ ν _ T hT p hp hframe Y hY C hC hvol
  let win : Set (Θ × SignedJointOutput h hd) :=
    {z | (z.1,z.2.1.1) ∈ Y ∧ z.2.1.2 ∈ horizontalRestartRows ℓ b ∧
      z.2.2 ∈ rectangularBox (fun _ : Fin 2 ↦ b)}
  have hwin : MeasurableSet win :=
    (hY.preimage (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))).inter
      (((measurableSet_horizontalRestartRows ℓ b).preimage (measurable_snd.comp (measurable_fst.comp measurable_snd))).inter
        (measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)))
  let cap := ENNReal.ofReal C*ENNReal.ofReal (ℓ^10*(2*b)^12)*ENNReal.ofReal ((2*b)^2)
  have hwinvol (θ) (hθ : θ ∈ T) : volume ((fun v ↦ (θ,v)) ⁻¹' win) ≤ cap := by
    have he : (fun v ↦ (θ,v)) ⁻¹' win = (((fun v ↦ (θ,v)) ⁻¹' Y) ×ˢ horizontalRestartRows ℓ b) ×ˢ
        rectangularBox (fun _ : Fin 2 ↦ b) := by
      ext z
      exact and_assoc.symm
    rw [he,Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
      volume_horizontalRestartRows hℓ hb,volume_rectangularBox _ (fun _ ↦ hb)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hvol θ hθ) bot_le) bot_le
  let E₀ := sampledPhysicalObservationSet (d := d) T p δ r l
    (4*max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹) B₀ s M V
  let G := (horizontalShellGrid X j).filter (fun g ↦ |g| ≤ X)
  let x (g : ↥G) : Fin 2 → ℝ := Pi.single 0 g.val
  have hx (g : ↥G) : ‖x g‖ ≤ X := by
    simpa [x,Pi.norm_single,Real.norm_eq_abs] using (mem_filter.mp g.property).2
  let obs (g : ↥G) (z : Form ((3+h)+1) (2*d) × Θ) :=
    affineSignedObservation hd (z.1,p z.2) r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) ℓ (x g)
  have hargs (g : ↥G) : Measurable (fun z : Form ((3+h)+1) (2*d) × Θ ↦ ((z.1,p z.2),x g)) :=
    (measurable_fst.prodMk (hp.comp measurable_snd)).prodMk measurable_const
  have hobs (g : ↥G) : Measurable (obs g) := by
    have H := (measurable_affineSignedObservation (h := h) hd r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) ℓ).comp (hargs g)
    exact H
  obtain ⟨hE₀,hsample,Hobs⟩ := Hmean hl hl₁ hr hr₁ hj hA hℓ e (hσ.trans (min_le_left ..))
    (hsc.trans (min_le_left ..)) ν hT p hp hframe
  let E (g : ↥G) := E₀ ∩ ((fun z ↦ (z.2,obs g z)) ⁻¹' win)
  let μ := (law ((3+h)+1) (2*d)).prod ν
  have hentry (g : ↥G) : μ (E g) ≤ ν T*(signedJointDensity D δ r j A ℓ*cap) := by
    apply fixed_window_probability μ ν volume hT E₀ win hwin Prod.snd (obs g) (measurable_snd.prodMk (hobs g)) _ hwinvol
    intro w hw
    simpa only [smul_zero,add_zero] using Hobs (x g) 0 (by simpa using hx g) w hw
  refine ⟨⋃ g, E g,MeasurableSet.iUnion (fun g ↦ hE₀.inter (hwin.preimage (measurable_snd.prodMk (hobs g)))),?_,?_⟩
  · have hsum := measure_iUnion_le (μ := μ) E
    rw [tsum_fintype] at hsum
    refine hsum.trans ((sum_le_sum (fun g _ ↦ hentry g)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply restart_grid_density G.card hδ hr hj hA hℓ hb hD.le hC
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) hj.le).trans
      ((horizontalShellGrid_card hX hj).trans (by linarith only [hj₁]))
  · intro θ hθ U hf hZ F P a B Q ha S hPr hla hal hflag g hg hgX f hlow
    let i : ↥G := ⟨g,mem_filter.mpr ⟨hg,hgX⟩⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    obtain ⟨hin,hval⟩ := hsample θ hθ U hf hZ S hPr hla hal
    refine ⟨hin,?_⟩
    have hid : obs i (F,θ) = S.signedWellObservation hd hj A e ℓ (x i) 0 := by
      simpa only [smul_zero,add_zero] using hval (x i) 0 (by simpa using hx i)
    change (θ,obs i (F,θ)) ∈ win
    rw [hid]
    have hdomain : P.r/(a*j)*(1+j+|e|)*‖x i+ℓ • 0‖ < t := by
      rw [hPr,smul_zero,add_zero]
      calc _ ≤ r/(l*j)*(1+j+|e|)*(X+5) := by
             have hxl : ‖x i‖ ≤ X+5 := by linarith only [hx i]
             gcongr
           _ ≤ t/2 := hsc.trans (min_le_right ..)
           _ < t := half_lt_self ht
    subst r
    exact and_assoc.mp (S.horizontal_restart_observation hd hj hℓ (x i) 0 hdomain
      ((fun z ↦ (θ,z)) ⁻¹' Y) hflag hlow)

/-- A measurable set contains every stopped form with bounded restarted rows at
some mesh point. Its probability includes the grid count, the two slopes, all
twelve nonlinear coefficients and the retained flag coordinates. -/
theorem horizontal_restart_probability (h d : ℕ) (hd : 4 ≤ 2*d)
    {δ c R t H J M X C₀ b : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hX : 0 ≤ X) (hC₀ : 0 ≤ C₀)
    (hb : 0 ≤ b) (Z V : ℝ) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
    ∀ {l r j A ℓ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → j ≤ 1 → 0 < A → 0 < ℓ → ∀ e : ℝ, r/l ≤ η →
      r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
      (law ((3+h)+1) (2*d)).prod ν E ≤
        ν T * ENNReal.ofReal (K*r^(20+4*h)*l^(11+h)*A^14*j^19*ℓ^16) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        ∀ g ∈ horizontalShellGrid X j, |g| ≤ X →
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) (Pi.single 0 g) ℓ
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ b) → (F,θ) ∈ E := by
  obtain ⟨C,hC,Hraw⟩ := small_quartic_flag_window h d hd Z hC₀
  obtain ⟨η,K,hη,hK,H⟩ := horizontal_restart_flag_probability h d hd (c := c) hδ hR ht hH hJ hM hX hb Z V
  refine ⟨η,K*C,hη,mul_nonneg hK hC,?_⟩
  intro l r j A ℓ hl hl₁ hr hr₁ hj hj₁ hA hℓ e hσ hsc Θ _ ν _ T hT p hp hframe
  obtain ⟨Y,hY,hvol,hsource⟩ := Hraw hr.le (hr₁.trans (by norm_num)) hl.le
  let W := (univ : Set Θ) ×ˢ Y
  obtain ⟨E,hE,hm,Hentry⟩ := H hl hl₁ hr hr₁ hj hj₁ hA hℓ e hσ hsc ν hT p hp hframe W
    (MeasurableSet.univ.prod hY) (C*r^(4+4*h)*l^(11+h)) (by positivity) (fun θ _ ↦ by
      have he : (fun z ↦ (θ,z)) ⁻¹' W = Y := by ext z; simp [W]
      rw [he]
      exact hvol.le)
  refine ⟨E,hE,hm.trans_eq ?_,?_⟩
  · congr 2
    rw [pow_add r 4,pow_add r 20]
    ring
  · intro θ hθ U hf hZ F P a B Q ha S hPr hla hal hF hbox
    apply Hentry θ hθ U hf hZ S hPr hla hal
    exact ⟨Set.mem_univ _,hsource _ U F hF hZ ha.le hal hbox⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
