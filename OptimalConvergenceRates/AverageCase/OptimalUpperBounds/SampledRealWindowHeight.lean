import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowCost
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthWindowCosts

/-! # The mixed height at a sampled planar residual

At a point in the protected signed chart, the twelve measured complex derivatives and the
two real slopes give the Taylor data of the same translated micro-profile. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
  {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
  {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)

/-- The observation used by `SignedJointSection` for the center `x + L • y`. -/
def SampledPlanarResidual.signedWellObservation (hd : 4 ≤ 2 * d) {j : ℝ}
    (hj : 0 < j) (A e L : ℝ) (x y : Fin 2 → ℝ) : SignedJointOutput h hd :=
  let f := S.signedProfile P.threshold_pos hj A e
  (((slopeNonlinearBlocks hd p U F).2, fun i ↦ (binaryComplexRow i f (realSlice (x + L • y))).re),
    slopeCoefficients (microProfile (realChartValue f) x L) y)

/-- The signed observation yields the true micro-profile rows, with the original
two mixed slots and their complement read from the same form. -/
theorem SampledPlanarResidual.signedWellObservation_output (hd : 4 ≤ 2 * d) {j L : ℝ}
    (hj : 0 < j) (A e : ℝ) (hL : 0 < L) (x y : Fin 2 → ℝ)
    (hx : P.r / (a * j) * (1 + j + |e|) * ‖x + L • y‖ < t) :
    let i := middleHardIndex h
    let m := splitMixedPair hd (softFlagEmbedding h) 1 (packedHardAxis h i)
      (packedHardAxis_outside i) (slopeNonlinearBlocks hd p U F).2
    let f := microProfile (realChartValue (S.signedProfile P.threshold_pos hj A e)) x L
    let q := binaryOutputEquiv (fun i ↦ binaryTaylorRow i f y)
    signedMixedOutput h hd L (y, S.signedWellObservation hd hj A e L x y) =
      (m.2, q.2.2, (y, q.2.1, q.1, slopeCoefficients f y), m.1) := by
  intro i m f q
  let g := S.signedProfile P.threshold_pos hj A e
  let σ := P.r / (a * j)
  have hσ : 0 < σ := div_pos P.threshold_pos (mul_pos ha hj)
  let T := signedChartFrame hσ.ne' hj.ne' e
  let W := (complexFrame T) ⁻¹' ball 0 t
  have hW : IsOpen W := isOpen_ball.preimage (complexFrame T).continuous
  have hg : AnalyticOnNhd ℂ g W := fun z hz ↦
    analyticAt_const.mul ((S.analytic_section _ hz).comp ((complexFrame T).analyticAt z))
  have hz : realSlice (x + L • y) ∈ W := by
    apply mem_ball_zero_iff.mpr
    exact (signedChartFrame_norm hσ hj e _).trans_lt
      ((mul_le_mul_of_nonneg_left (norm_realSlice_le _) (by positivity)).trans_lt hx)
  let b := fun k ↦ (binaryComplexRow k g (realSlice (x + L • y))).re
  have hrow : b = fun k ↦ binaryTaylorRow k (realChartValue g) (x + L • y) :=
    funext (binaryComplexRow_real hW hg _ hz)
  have he : microTaylorBlocks L (binaryOutputEquiv b) = q := by
    rw [hrow, ← micro_taylor_blocks (realChartValue g) x y hL]
  let q' := microTaylorBlocks L (binaryOutputEquiv b)
  change (m.2, q'.2.2, (y, q'.2.1, q'.1, slopeCoefficients f y), m.1) = _
  change q' = q at he
  rw [he]

private theorem signedFifthDirection_norm {G j e : ℝ} (hj : 0 < j) (hG : 1 + j + |e| ≤ G)
    {u : Fin 2 → ℝ} (hu : ‖u‖ ≤ 1) : ‖signedFifthDirection j e u‖ ≤ G := by
  have h₁ : 1 ≤ G := by linarith only [hj, hG, abs_nonneg e]
  have h (i : Fin 2) : |u i| ≤ 1 := (norm_le_pi_norm u i).trans hu
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans h₁)).mpr
  intro i
  fin_cases i
  · change |j * u 0 + e * u 1| ≤ G
    calc _ ≤ |j * u 0| + |e * u 1| := abs_add_le ..
         _ ≤ j * 1 + |e| * 1 := by
           rw [abs_mul, abs_mul, abs_of_pos hj]
           exact add_le_add (mul_le_mul_of_nonneg_left (h 0) hj.le)
             (mul_le_mul_of_nonneg_left (h 1) (abs_nonneg _))
         _ ≤ G := by linarith only [hG]
  · exact (h 1).trans h₁

set_option maxHeartbeats 800000 in
-- The final comparison unfolds the split Gaussian coordinates and the micro-profile Taylor rows.
/-- The measured real-well height majorizes the weight of an actual shallow direction.
The flag bounds and weak fifth coefficient are imposed on the original form. The mixed-slot
window, hard curvature test and retained complement cutoff follow from these data. -/
theorem sampled_real_window_height (h d : ℕ) (hd : 2 ≤ d) {R t J M V G Z C₀ c δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG₀ : 0 ≤ G)
    (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ B₀ C₁ K₁ : ℝ, 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
    ∀ {l a B H Q : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2 * l → a ≤ 1 →
      let σ := P.r / a
      σ ≤ 1 → σ ≤ t / 4 → J * σ ^ 2 ≤ min R (t / 8) / 4 →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀ * jetWidth P.r a (slotKind k)) →
      ∀ {j A L : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L) (e : ℝ)
        (two : Bool) (x y u : Fin 2 → ℝ) (X D T W C η Bv K Rv δv s₀ : ℝ),
      1 + j + |e| ≤ G → 0 ≤ T → ‖x + L • y‖ ≤ X →
      let ρ := P.r / (a * j)
      ρ ≤ 1 → ρ * G * X ≤ t / 2 →
      let τ := C * ρ / (Real.sqrt A * j ^ 2)
      let f := microProfile (realChartValue (S.signedProfile P.threshold_pos hj A e)) x L
      let q := binaryOutputEquiv (fun i ↦ binaryTaylorRow i f y)
      let z : RealWellSlice := (y, q.2.1, q.1, slopeCoefficients f y)
      let ε := C₁ * ((W + T * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G) * ρ)
      let hd' : 4 ≤ 2 * d := by omega
      let Y := retainedFlagWindow h hd' P.r l (4 * C₀) K₁
      η ≤ |q.2.2 0| → ShallowOutputWindows q (slopeCoefficients f y) u D T τ →
      realVertexWindow two q.2.2 z u D T Bv τ δv s₀ →
      |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5| ≤ W * ρ →
      ENNReal.ofReal (K * τ ^ 3 / max τ |measuredTransverseMinimum u q Rv|) ≤
        mixedRealWellHeight hd' two (rationalDenominator d p U) j e (1 + 8 * C₀) l B₀ ε η
          D T Bv K Rv τ δv s₀ Y
          (signedMixedOutput h hd' L (y, S.signedWellObservation hd' hj A e L x y)) := by
  obtain ⟨B₀, C₁, hB₀, hC₁, hphys⟩ :=
    sampled_mixed_fifth_window (c := c) h d hd hR ht hJ hM hV hG₀ hZ hC₀ hδ
  obtain ⟨K₁, hK₁, hflag⟩ := sampled_retained_flag_window h d (by omega) Z
  refine ⟨B₀, C₁, K₁, hB₀, hC₁, hK₁, ?_⟩
  intro l a B H Q ha p U F P S hF hp hl hla hal ha₁ σ hσ hσt hsep hbox
    j A L hj hA hL e two x y u X D T W C η Bv K Rv δv s₀ hG hT hx ρ hρ₁ hρX
    τ f q z ε hd' Y hη hwin hvert hw
  have hρ : 0 < ρ := div_pos P.threshold_pos (mul_pos ha hj)
  have hxy : ρ * (1 + j + |e|) * ‖x + L • y‖ < t :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hG hρ.le) hx (norm_nonneg _)
      (mul_nonneg hρ.le hG₀)).trans_lt (hρX.trans_lt (by linarith only [ht]))
  have hmic : AnalyticAt ℝ f y := by
    let T₀ := signedChartFrame hρ.ne' hj.ne' e
    have hmem : complexFrame T₀ (realSlice (x + L • y)) ∈ ball 0 t :=
      mem_ball_zero_iff.mpr ((signedChartFrame_norm hρ hj e _).trans_lt
        ((mul_le_mul_of_nonneg_left (norm_realSlice_le _) (by positivity)).trans_lt hxy))
    have hg : AnalyticAt ℂ (S.signedProfile P.threshold_pos hj A e) (realSlice (x + L • y)) :=
      analyticAt_const.mul ((S.analytic_section _ hmem).comp ((complexFrame T₀).analyticAt _))
    let scale : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := L • ContinuousLinearMap.id ℝ _
    have hmap : AnalyticAt ℝ (fun z : Fin 2 → ℝ ↦ x + L • z) y :=
      analyticAt_const.add (scale.analyticAt y)
    exact analyticAt_const.mul ((analytic_realChartValue hg).comp
      (f := fun z : Fin 2 → ℝ ↦ x + L • z) hmap)
  have h₄ : |unitWellCoeff f y u 0 4| ≤ T * τ ^ 2 := by
    rw [unitWellCoeff_output_quartic hmic]
    exact hwin.depth
  have hu := (vertexFrame_norm hwin.unit).1
  have herr := weak_signed_fifth_cost S hj hA e x y u hG ht hM hT hL ha₁ hσ hx hu
    hρ₁ hρX h₄ hw
  have hb := hflag p U F hF hp P.threshold_pos.le hl.le ha.le hal hC₀ hbox
  obtain ⟨hh, hf⟩ := hphys S (signedFifthDirection j e u) 1 hF hp
    (signedFifthDirection_norm hj hG hu) hl hla hal ha₁ hσ hσt hsep hbox
  rw [S.signedWellObservation_output hd' hj A e hL x y hxy]
  exact mixedRealWellHeight_of_direction hd' two (rationalDenominator d p U)
    (q := q.2.2) (z := z) (u := u) hb hh hη hwin hvert
    ⟨hf.1, hf.2.1, hf.2.2.trans (mul_le_mul_of_nonneg_left herr hC₁.le)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
