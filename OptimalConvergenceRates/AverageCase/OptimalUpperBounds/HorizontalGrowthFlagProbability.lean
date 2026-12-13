import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalMicroGrowthEvent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartProbability

/-! Gaussian probability at a moving affine frame for bounded horizontal jets
and failed quadratic growth at one point of the prescribed mesh. The physical
remainder window may depend measurably on the frame. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem growth_grid_density (n : ℕ) {δ r j A ℓ X Y b D C κ : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hY : 0 ≤ Y) (hb : 0 ≤ b) (hD : 0 ≤ D) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hn : (n : ℝ)*j ≤ 2*X+1) :
    (n : ℝ≥0∞)*(signedJointDensity D δ r j A ℓ * ENNReal.ofReal (8*Real.pi*Y*κ*(2*b)) *
      (ENNReal.ofReal C*ENNReal.ofReal (ℓ^10*(2*b)^12))) ≤
    ENNReal.ofReal ((D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*(8*Real.pi*Y*(2*b))*(2*b)^12*(2*X+1))*C*
      r^16*A^14*j^19*ℓ^16*κ) := by
  unfold signedJointDensity
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let k := D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*(8*Real.pi*Y*(2*b))*(2*b)^12*C
  calc _ = ((n : ℝ)*j)*(k*r^16*A^14*j^19*ℓ^16*κ) := by dsimp only [k]; ring
       _ ≤ (2*X+1)*(k*r^16*A^14*j^19*ℓ^16*κ) := mul_le_mul_of_nonneg_right hn (by dsimp only [k]; positivity)
       _ = _ := by dsimp only [k]; ring

set_option maxHeartbeats 650000 in
theorem horizontal_growth_flag_probability (h d : ℕ) (hd : 4 ≤ 2*d)
    {δ c R t H J M X Y b : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hb : 0 ≤ b) (Z V : ℝ) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
    ∀ {l r j A ℓ κ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → j ≤ 1 → 0 < A → 0 < ℓ → ℓ ≤ 1 → 0 < κ → κ ≤ 1 → ∀ e : ℝ, r/l ≤ η →
      r/(l*j)*(1+j+|e|)*(X+Y+5) ≤ η →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∀ W : Set (Θ × (slopeJetRemainder hd (softFlagEmbedding h) → ℝ)), MeasurableSet W →
    ∀ C : ℝ, 0 ≤ C → (∀ θ ∈ T, volume ((fun z ↦ (θ,z)) ⁻¹' W) ≤ ENNReal.ofReal C) →
    ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
      (law ((3+h)+1) (2*d)).prod ν E ≤ ν T*ENNReal.ofReal (K*C*r^16*A^14*j^19*ℓ^16*κ) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → (θ,(slopeNonlinearBlocks hd (p θ).1 U F).2) ∈ W →
        ∀ g ∈ horizontalShellGrid X j, |g| ≤ X →
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) (Pi.single 0 g) ℓ
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ b) →
        ¬HasQuadraticGrowth (fun y ↦ f (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0 → (F,θ) ∈ E := by
  classical
  obtain ⟨η,D,hη,hD,Hphys⟩ := physical_micro_growth_event h d hd (c := c) hδ hR ht hH hJ hM (add_nonneg hX hY) Z V
  let K := D*((2^12*δ^14)⁻¹*2)*(δ^2/4)*(8*Real.pi*Y*(2*b))*(2*b)^12*(2*X+1)
  refine ⟨min η (t/2),K,lt_min hη (by positivity),by dsimp only [K]; positivity,?_⟩
  intro l r j A ℓ κ hl hl₁ hr hr₁ hj hj₁ hA hℓ hℓ₁ hκ hκ₁ e hσ hsc Θ _ ν _ T hT p hp hframe W hW C hC hvol
  let G := (horizontalShellGrid X j).filter (fun g ↦ |g| ≤ X)
  let x (g : ↥G) : Fin 2 → ℝ := Pi.single 0 g.val
  have hx (g : ↥G) : ‖x g‖ ≤ X := by
    simpa [x,Pi.norm_single,Real.norm_eq_abs] using (mem_filter.mp g.property).2
  have hdisk (g : ↥G) : ‖x g‖+ℓ*Y ≤ X+Y := add_le_add (hx g) (mul_le_of_le_one_left hY hℓ₁)
  choose E obs hE ho H using fun g ↦ Hphys hl hl₁ hr hr₁ hj hA hℓ hY (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)
    hκ hκ₁ e (hσ.trans (min_le_left ..)) (hsc.trans (min_le_left ..)) (x g) (hdisk g)
  let args (z : Form ((3+h)+1) (2*d) × Θ) := (z.1,p z.2)
  have hargs : Measurable args := measurable_fst.prodMk (hp.comp measurable_snd)
  let event (g : ↥G) : Set (Form ((3+h)+1) (2*d) × Θ) :=
    {z | z.2 ∈ T ∧ args z ∈ E g ∧ (z.2,(obs g (args z)).1.1) ∈ W ∧
      (obs g (args z)).1.2 ∈ horizontalRestartRows ℓ b}
  have hevent (g : ↥G) : MeasurableSet (event g) := by
    have hu := measurable_fst.comp ((ho g).comp hargs)
    exact (hT.preimage measurable_snd).inter (((hE g).preimage hargs).inter
      ((hW.preimage (measurable_snd.prodMk (measurable_fst.comp hu))).inter
        ((measurableSet_horizontalRestartRows ..).preimage (measurable_snd.comp hu))))
  let μ := law ((3+h)+1) (2*d)
  let cap := signedJointDensity D δ r j A ℓ * ENNReal.ofReal (8*Real.pi*Y*κ*(2*b)) *
    (ENNReal.ofReal C*ENNReal.ofReal (ℓ^10*(2*b)^12))
  have hentry (g : ↥G) : μ.prod ν (event g) ≤ ν T*cap := by
    rw [Measure.prod_apply_symm (hevent g)]
    calc _ ≤ ∫⁻ θ, T.indicator (fun _ ↦ cap) θ ∂ν := by
             apply lintegral_mono
             intro θ
             by_cases hθ : θ ∈ T
             · rw [indicator_of_mem hθ]
               obtain ⟨U,hpU,hZ⟩ := hframe θ hθ
               let frame (F : Form ((3+h)+1) (2*d)) := (F,(frameParameters (p θ).1 U).1)
               let win := ((fun v ↦ (θ,v)) ⁻¹' W) ×ˢ horizontalRestartRows ℓ b
               have heq : (fun F ↦ (F,θ)) ⁻¹' event g = frame ⁻¹' E g ∩
                   (fun F ↦ (obs g (frame F)).1) ⁻¹' win := by
                 ext F
                 change (θ ∈ T ∧ _ ∧ _ ∧ _) ↔ _
                 rw [and_iff_right hθ]
                 have he : args (F,θ) = frame F := congrArg (Prod.mk F) hpU
                 rw [he]
                 rfl
               change μ ((fun F ↦ (F,θ)) ⁻¹' event g) ≤ cap
               rw [heq]
               have hm := (H g (p θ).1 U hZ).2 win
                 ((hW.preimage (measurable_prodMk_left (x := θ))).prod (measurableSet_horizontalRestartRows ..))
               apply hm.trans
               apply mul_le_mul_of_nonneg_left _ bot_le
               change volume (((fun v ↦ (θ,v)) ⁻¹' W) ×ˢ horizontalRestartRows ℓ b) ≤ _
               rw [Measure.volume_eq_prod,Measure.prod_prod,volume_horizontalRestartRows hℓ hb]
               exact mul_le_mul_of_nonneg_right (hvol θ hθ) bot_le
             · rw [indicator_of_notMem hθ]
               have he : (fun F ↦ (F,θ)) ⁻¹' event g = ∅ :=
                 eq_empty_iff_forall_notMem.mpr fun _ hz ↦ hθ hz.1
               simp only [he,measure_empty,le_refl]
         _ = _ := (lintegral_indicator_const hT _).trans (mul_comm ..)
  refine ⟨⋃ g, event g,MeasurableSet.iUnion hevent,?_,?_⟩
  · have hsum := measure_iUnion_le (μ := μ.prod ν) event
    rw [tsum_fintype] at hsum
    refine hsum.trans ((sum_le_sum (fun g _ ↦ hentry g)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply growth_grid_density G.card hδ hr hj hA hℓ hY hb hD.le hC hκ.le
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le ..) hj.le).trans
      ((horizontalShellGrid_card hX hj).trans (by linarith only [hj₁]))
  · intro θ hθ U hpU hZ F P a B Q ha S hPr hla hal hflag g hg hgX f hlow hfail
    let i : ↥G := ⟨g,mem_filter.mpr ⟨hg,hgX⟩⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    have hdomain : P.r/(a*j)*(1+j+|e|)*‖x i+ℓ • 0‖ < t := by
      rw [hPr,smul_zero,add_zero]
      calc _ ≤ r/(l*j)*(1+j+|e|)*(X+Y+5) := by
             have hxl : ‖x i‖ ≤ X+Y+5 := by linarith only [hx i,hY]
             gcongr
           _ ≤ t/2 := hsc.trans (min_le_right ..)
           _ < t := half_lt_self ht
    obtain ⟨hoS,hs⟩ := (H i (p θ).1 U hZ).1 S hPr hla hal
    subst r
    obtain ⟨⟨hw,hrow⟩,hbox⟩ := S.horizontal_restart_observation hd hj hℓ (x i) 0 hdomain
      ((fun z ↦ (θ,z)) ⁻¹' W) hflag hlow
    let v := S.signedWellObservation hd hj A e ℓ (x i) 0
    have hv : ‖v.2‖ ≤ b := (pi_norm_le_iff_of_nonneg hb).mpr fun k ↦ abs_le.mpr ⟨hbox.1 k,hbox.2 k⟩
    have ht' := tiltSamplingDisk_bound hb (WithLp.toLp 2 v.2) ⟨v.2,mem_closedBall_zero_iff.mpr hv,rfl⟩
    have he : args (F,θ) = (F,(frameParameters (p θ).1 U).1) := congrArg (Prod.mk F) hpU
    refine ⟨hθ,?_,?_,?_⟩ <;> rw [he]
    · exact hs ht' hfail
    · rw [hoS]
      exact hw
    · rw [hoS]
      exact hrow

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
