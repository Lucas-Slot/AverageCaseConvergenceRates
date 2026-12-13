import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeFiber
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowthCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltModulus

/-! On a fixed nonlinear fiber the restarted objectives differ by their actual
linear tilts and an additive constant. Failed quadratic growth therefore costs
one power of the curvature in addition to the signed slope Jacobian. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem micro_growth_of_affine_tilt {f g : (Fin 2 → ℝ) → ℝ} (x : Fin 2 → ℝ)
    {L Y κ C : ℝ} (hL : 0 < L) (v : Fin 2 → ℝ)
    (he : ∀ y : Fin 2 → ℝ, ‖y‖ ≤ Y → g (x+L • y) =
      f (x+L • y)+(slopeFunctional v (x+L • y)+C)) :
    let F := microProfile f x L
    let G := microProfile g x L
    slopeCoefficients G 0 = slopeCoefficients F 0+(L^3)⁻¹ • v →
    HasQuadraticGrowth (fun y ↦ F (WithLp.ofLp y)) (tiltSamplingDisk Y) κ
      (WithLp.toLp 2 (slopeCoefficients F 0)-WithLp.toLp 2 (slopeCoefficients G 0)) →
    HasQuadraticGrowth (fun y ↦ G (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0 := by
  intro F G hd hg
  let a := WithLp.toLp 2 (slopeCoefficients F 0)-WithLp.toLp 2 (slopeCoefficients G 0)
  have ha : a = -WithLp.toLp 2 ((L^3)⁻¹ • v) := by
    ext i
    change slopeCoefficients F 0 i-slopeCoefficients G 0 i = -_
    rw [hd]
    simp
  let t := (L^4)⁻¹*(slopeFunctional v x+C)
  have hv (y : TiltPlane) (hy : y ∈ tiltSamplingDisk Y) :
      tiltedObjective (fun w ↦ G (WithLp.ofLp w)) 0 y =
        tiltedObjective (fun w ↦ F (WithLp.ofLp w)) a y+t := by
    obtain ⟨w,hw,rfl⟩ := hy
    have hh : ⟪WithLp.toLp 2 ((L^3)⁻¹ • v),WithLp.toLp 2 w⟫_ℝ = (L^3)⁻¹*slopeFunctional v w := by
      simp [PiLp.inner_apply,Real.inner_apply,slopeFunctional_apply,Finset.mul_sum,mul_comm,mul_left_comm]
      ring
    simp only [tiltedObjective,ha,inner_zero_left,sub_zero,inner_neg_left,sub_neg_eq_add,hh,WithLp.ofLp_toLp]
    dsimp only [F,G,microProfile,t]
    rw [he w (mem_closedBall_zero_iff.mp hw),map_add,map_smul,smul_eq_mul]
    field_simp
    <;> ring
  obtain ⟨w,hw,hh⟩ := hg
  exact ⟨w,hw,fun y hy ↦ by linarith only [hv y hy,hv w hw,hh y hy]⟩

def SignedMicroGrowthSection {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l : ℝ) {δ r j : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j) (c B R t H J M Q V A e L : ℝ)
    (x : Fin 2 → ℝ) (Y b κ : ℝ)
    (z : TiltPlane × (slopeComplement hd (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a)
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧
    let f := microProfile (realChartValue (S.signedProfile hr hj A e)) x L
    ‖WithLp.toLp 2 (slopeCoefficients f 0)‖ ≤ b ∧
    ¬HasQuadraticGrowth (fun y ↦ f (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0

theorem signed_micro_growth_fiber_volume (h : ℕ) {J R t H : ℝ} (hJ : 0 ≤ J) (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
      {l δ r j A L P₀ Y b κ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j)
      (hA : 0 < A) (hL : 0 < L) (c B M Q V e : ℝ) (x : Fin 2 → ℝ),
      0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 → ‖x‖+L*Y ≤ P₀ →
      r/l ≤ η → r/(l*j)*(1+j+|e|)*(P₀+5) ≤ η →
      ∀ (z : slopeComplement hd (softFlagEmbedding h) → ℝ) (E : Set TiltPlane),
      (∀ v ∈ E, SignedMicroGrowthSection hd p U l hδ hr hj c B R t H J M Q V A e L x Y b κ (v,z)) →
      volume E ≤ ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4) * ENNReal.ofReal (8*Real.pi*Y*κ*b) := by
  obtain ⟨ηs,hηs,Hs⟩ := signed_slope_fiber_volume h hJ hR ht hH
  obtain ⟨ηf,hηf,Hf⟩ := frozen_signed_slope_profile h hJ hR ht hH
  refine ⟨min ηs ηf,lt_min hηs hηf,?_⟩
  intro d hd p U l δ r j A L P₀ Y b κ hl hδ hr hj hA hL c B M Q V e x hY hb hκ hκ₁ hx hσ hscale z E hstop
  by_cases hn : E.Nonempty
  · obtain ⟨v₀,hv₀⟩ := hn
    obtain ⟨F,P,a,ha,S,hraw,hPr,hla,hal,_,_⟩ := hstop v₀ hv₀
    let f := realChartValue (S.signedProfile hr hj A e)
    let F₀ := microProfile f x L
    let Q₀ (y : TiltPlane) := F₀ (WithLp.ofLp y)
    let a₀ := WithLp.toLp 2 (slopeCoefficients F₀ 0)
    let disk := tiltSamplingDisk Y
    have hx₀ : ‖x‖ ≤ P₀ := (le_add_of_nonneg_right (mul_nonneg hL.le hY)).trans hx
    have hP₀ := (norm_nonneg x).trans hx₀
    have hin (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ Y) : x+L • y ∈ ball 0 (P₀+5) := by
      rw [mem_ball_zero_iff]
      apply (norm_add_le ..).trans_lt
      rw [norm_smul,Real.norm_of_nonneg hL.le]
      linarith only [hx,mul_le_mul_of_nonneg_left hy hL.le]
    have hsmall {a' : ℝ} (hs : l ≤ a') : r/a' ≤ ηf :=
      (div_le_div_of_nonneg_left hr.le hl hs).trans (hσ.trans (min_le_right ..))
    have hbound := hscale.trans (min_le_right .. : min ηs ηf ≤ ηf)
    have hself := Hf hd p U F F hl ha ha hδ S S hla hal hla hal
      (hPr ▸ hsmall hla) (hPr ▸ hsmall hla) rfl hr hj hA e hP₀ hbound
    have hcont : ContinuousOn Q₀ disk := by
      rintro _ ⟨w,hw,rfl⟩
      have hh : ContinuousAt f (x+L • w) :=
        (hself.1 _ (hin w (mem_closedBall_zero_iff.mp hw))).continuousAt
      have hc : Continuous (fun y : TiltPlane ↦ x+L • WithLp.ofLp y) :=
        continuous_const.add ((PiLp.continuous_ofLp ..).const_smul L)
      have hu : ContinuousAt (fun y : TiltPlane ↦ f (x+L • WithLp.ofLp y)) (WithLp.toLp 2 w) :=
        hh.comp (f := fun y : TiltPlane ↦ x+L • WithLp.ofLp y) hc.continuousAt
      exact (continuousAt_const.mul hu).continuousWithinAt
    let bad := {v ∈ closedBall a₀ b | tiltModulus Q₀ disk v < κ}
    let W := (fun w : Fin 2 → ℝ ↦ a₀-WithLp.toLp 2 w) ⁻¹' bad
    have hwin : volume W = volume bad := by
      let i := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      have hi : MeasurePreserving i volume volume := PiLp.volume_preserving_toLp (Fin 2)
      change volume (i ⁻¹' ((fun w : TiltPlane ↦ a₀-w) ⁻¹' bad)) = _
      rw [hi.measure_preimage_equiv]
      change volume ((fun w : TiltPlane ↦ a₀-w) ⁻¹' bad) = _
      simp only [sub_eq_add_neg]
      change volume (Neg.neg ⁻¹' ((fun w : TiltPlane ↦ a₀+w) ⁻¹' bad)) = _
      rw [Measure.measure_preimage_neg,measure_preimage_add]
    have hvol : volume bad ≤ ENNReal.ofReal (8*Real.pi*Y*κ*b) := by
      rw [← ofReal_measureReal (measure_ne_top_of_subset (show bad ⊆ closedBall a₀ b from fun _ hh ↦ hh.1)
        (isCompact_closedBall ..).measure_ne_top)]
      apply ENNReal.ofReal_le_ofReal
      apply (area_tiltModulus_lt (tiltSamplingDisk_compact Y) (tiltSamplingDisk_nonempty hY) hcont hb hκ hκ₁
        (tiltSamplingDisk_bound hY) a₀).trans_eq
      ring
    apply (Hs hd p U hl hδ hr hj hA hL c B M Q V e x 0 hP₀ (by simpa using hx₀)
      (hσ.trans (min_le_left ..)) (hscale.trans (min_le_left ..)) z E W ?_).trans
    · rw [hwin]
      exact mul_le_mul_of_nonneg_left hvol bot_le
    intro v hv
    obtain ⟨G,P',a',ha',S',hraw',hPr',hla',hal',hgrad,hfail⟩ := hstop v hv
    refine ⟨G,P',a',ha',S',hraw',hPr',hla',hal',?_⟩
    let g := realChartValue (S'.signedProfile hr hj A e)
    let G₀ := microProfile g x L
    let a₁ := WithLp.toLp 2 (slopeCoefficients G₀ 0)
    change a₀-a₁ ∈ bad
    refine ⟨?_,lt_of_not_ge (fun hh ↦ hfail ?_)⟩
    · rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
      exact hgrad
    have Hfg := Hf hd p U F G hl ha ha' hδ S S' hla hal hla' hal'
      (hPr ▸ hsmall hla) (hPr' ▸ hsmall hla') ((congrArg Prod.snd hraw').trans (congrArg Prod.snd hraw).symm)
      hr hj hA e hP₀ hbound
    let u := WithLp.ofLp v-WithLp.ofLp v₀
    let w := (signedSlopeMatrix δ A r j 1 e).mulVec u
    have he := Hfg.2
    simp only [hraw,hraw'] at he
    have hxmem := hin 0 (by simpa using hY)
    have hdiff := micro_slope_difference x 0 hL δ A r j e u (Hfg.1 _ hxmem).differentiableAt
      (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxmem))
    rw [signedSlopeMatrix_micro] at hdiff
    apply micro_growth_of_affine_tilt x hL w (fun y hy ↦ he (hin y hy)) hdiff
    exact (le_tiltModulus_iff (tiltSamplingDisk_compact Y) (tiltSamplingDisk_nonempty hY) hcont
      ⟨hκ.le,hκ₁⟩ (a₀-a₁)).mp hh
  · simp [not_nonempty_iff_eq_empty.mp hn]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
