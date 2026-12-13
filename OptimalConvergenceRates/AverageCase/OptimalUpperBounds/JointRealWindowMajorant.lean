import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineMixedWindowHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SelectedDiskEnvelope
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingPhysicalSignedHeightMean

/-! The selected real-well height as a joint Borel function of the form and sampled flag. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

theorem RealWellMeasuredWindow.affineHeightAtScale_mean {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (A : AffineParameters (3 + h)) (e : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {δ r l α j θ C ε : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l) (hα : 0 < α)
    (hj : 0 < j) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hw : W.positive) (hguard : W.guardAtScale ℓ r l α j θ) :
    signedJointDensity C δ r j (α ^ 2) ℓ * (∫⁻ v : Plane × SignedJointOutput h hd,
      W.affineHeightAtScale hd two A ℓ δ r l α j e ε v.1 v.2) ≤
      ENNReal.ofReal ((2 * ε) ^ 2) * W.budgetAtScale (h := h) hd two ℓ C δ r l α j θ := by
  obtain ⟨hf, hkf, hb₀, hh, hχ, hD, hB, hP, hK, hs, hT, hξ⟩ := hw
  have H := signed_real_window_shell hd two (affineRationalDenominator d A) e W.transverseRadius
    hr hl hα hj hℓ hC hδ hf hkf hb₀ hh (by norm_num) hχ hθ hθ₁ hD hB hP hK
    hs hT (mul_nonneg hξ hε) hguard.1 hguard.2.1 hguard.2.2
  let c := ENNReal.ofReal (j⁻¹ ^ 2 * (δ ^ 2 / 2 * (α ^ 2 * r ^ 4 * ℓ ^ 4)))
  let g (v : Plane × SignedJointOutput h hd) := mixedRealWellHeight hd two
    (affineRationalDenominator d A) j e W.hardBound l W.fifthBound (W.fifthWidth * (r / (l * j)))
    ((1 / 2 : ℝ) / 2) W.derivativeBound W.shallowBound W.centerBound W.heightBound
    W.transverseRadius (W.scale * ℓ * r / (l * α * j ^ 3)) (W.thickness * ε) W.separation
    (retainedFlagWindow h hd r l W.flagBound W.retainedBound) (signedMixedOutput h hd ℓ v)
  have hg : Measurable g := (mixedRealWellHeight_measurable hd two _ j e _ l _ _ _ _ _ _ _
    _ _ _ _ measurableSet_Icc).comp (signed_mixed_output_map h d hd hℓ).1
  change _ * (∫⁻ v, c * g v) ≤ _
  rw [lintegral_const_mul _ hg, mul_left_comm _ c, ← mul_assoc]
  apply H.trans_eq
  have he : ENNReal.ofReal ((W.thickness * ε) ^ 2) = ENNReal.ofReal ((2 * ε) ^ 2) *
      ENNReal.ofReal ((W.thickness / 2) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  dsimp only [RealWellMeasuredWindow.budgetAtScale]
  rw [he, mul_assoc]

theorem RealWellMeasuredWindow.affineHeight_mean {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (A : AffineParameters (3 + h)) (e : ℝ)
    {δ r l α j θ C ε : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l) (hα : 0 < α)
    (hj : 0 < j) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hw : W.positive) (hguard : W.guard r l α j θ) :
    signedJointDensity C δ r j (α ^ 2) 1 * (∫⁻ v : Plane × SignedJointOutput h hd,
      W.affineHeight hd two A δ r l α j e ε v.1 v.2) ≤
      ENNReal.ofReal ((2 * ε) ^ 2) * W.budget (h := h) hd two C δ r l α j θ :=
  W.affineHeightAtScale_mean hd two A e zero_lt_one hδ hr hl hα hj hθ hθ₁ hC hε hw hguard

/-- The order of integration places the sampler outside the signed spatial observation. -/
private theorem lintegral_center_sampler {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (ν : Measure Θ) [SFinite ν] (μ : Measure Y) [SFinite μ]
    (w : Plane × (Θ × Y) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ v, w v ∂volume.prod (ν.prod μ)) =
      ∫⁻ θ, ∫⁻ v : Plane × Y, w (v.1, θ, v.2) ∂volume.prod μ ∂ν := by
  let f (z : Plane × Θ) := ∫⁻ v, w (z.1, z.2, v) ∂μ
  have hf : Measurable f :=
    (hw.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).lintegral_prod_right'
  calc
    _ = ∫⁻ y : Plane, ∫⁻ θ, f (y, θ) ∂ν := by
      rw [lintegral_prod _ hw.aemeasurable]
      apply lintegral_congr
      intro y
      exact lintegral_prod _ (hw.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ θ, ∫⁻ y : Plane, f (y, θ) ∂volume ∂ν :=
      (lintegral_prod _ hf.aemeasurable).symm.trans (lintegral_prod_symm _ hf.aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro θ
      exact (lintegral_prod _ (hw.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable).symm

/-- All inputs are jointly observable, including the flag parameter retained by the output law. -/
def RealWellMeasuredWindow.affineMajorantAtScale {Ω Θ : Type*} {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (A : Θ → AffineParameters (3 + h)) (ℓ δ r l α j e : ℝ)
    (E : Set (Ω × Θ)) (obs : (Ω × Θ) × Plane → SignedJointOutput h hd) (ε : ℕ → ℝ) :
    Ω × Θ → ℝ≥0∞ :=
  observedSelectedEnvelope E (closedBall 0 W.centerBound) (fun z ↦ (z.1.2, obs z))
    (fun n v ↦ W.affineHeightAtScale hd two (A v.2.1) ℓ δ r l α j e (ε n) v.1 v.2.2) ε

def RealWellMeasuredWindow.affineMajorant {Ω Θ : Type*} {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (A : Θ → AffineParameters (3 + h)) (δ r l α j e : ℝ)
    (E : Set (Ω × Θ)) (obs : (Ω × Θ) × Plane → SignedJointOutput h hd) (ε : ℕ → ℝ) :
    Ω × Θ → ℝ≥0∞ :=
  W.affineMajorantAtScale hd two A 1 δ r l α j e E obs ε

theorem RealWellMeasuredWindow.affineMajorantAtScale_mean {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d) (two : Bool)
    {A : Θ → AffineParameters (3 + h)} (hA : Measurable A) (e : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {δ r l α j θ C : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l) (hα : 0 < α)
    (hj : 0 < j) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    (hw : W.positive) (hguard : W.guardAtScale ℓ r l α j θ)
    (μ : Measure Ω) [SFinite μ] (ν : Measure Θ) [SFinite ν] (T : Set Θ)
    {E : Set (Ω × Θ)} (hE : MeasurableSet E)
    {obs : (Ω × Θ) × Plane → SignedJointOutput h hd} (hobs : Measurable obs)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hden : ∀ y ∈ closedBall 0 W.centerBound, ∀ w : Θ × SignedJointOutput h hd → ℝ≥0∞,
      Measurable w → (∫⁻ z in E, w (z.2, obs (z, y)) ∂μ.prod ν) ≤
        signedJointDensity C δ r j (α ^ 2) ℓ * ∫⁻ v, w v ∂(ν.restrict T).prod volume) :
    let B := W.affineMajorantAtScale hd two A ℓ δ r l α j e E obs ε
    Measurable B ∧ (∀ z ∈ E, ∀ b, SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
      (fun n y ↦ W.affineHeightAtScale hd two (A z.2) ℓ δ r l α j e (ε n) y (obs (z, y))) b → b ≤ B z) ∧
      (∫⁻ z, B z ∂μ.prod ν) ≤ ν T * W.budgetAtScale (h := h) hd two ℓ C δ r l α j θ := by
  let w (n : ℕ) (v : Plane × (Θ × SignedJointOutput h hd)) :=
    W.affineHeightAtScale hd two (A v.2.1) ℓ δ r l α j e (ε n) v.1 v.2.2
  have hm (n) : Measurable (w n) := W.measurable_affineHeightAtScale hd two
    (hA.comp (measurable_fst.comp measurable_snd)) hℓ δ r l α j e (ε n)
    measurable_fst (measurable_snd.comp measurable_snd)
  let J := signedJointDensity C δ r j (α ^ 2) ℓ
  have hJ : J ≠ ⊤ := signed_joint_density_finite C δ r j (α ^ 2) ℓ
  apply observed_selected_envelope (μ.prod ν) ((ν.restrict T).prod volume) hE
    measurableSet_closedBall (fun z ↦ (z.1.2, obs z))
    ((measurable_snd.comp measurable_fst).prodMk hobs) hJ hden w hm ε hε
  intro n
  rw [lintegral_center_sampler _ _ _ (hm n), ← lintegral_const_mul' _ _ hJ]
  calc
    _ ≤ ∫⁻ _θ in T, ENNReal.ofReal ((2 * ε n) ^ 2) * W.budgetAtScale (h := h) hd two ℓ C δ r l α j θ ∂ν :=
      lintegral_mono fun p ↦ W.affineHeightAtScale_mean hd two (A p) e hℓ hδ hr hl hα hj hθ hθ₁ hC
        (hε n).le hw hguard
    _ = _ := by rw [setLIntegral_const]; ac_rfl

theorem RealWellMeasuredWindow.affineMajorant_mean {Ω Θ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d) (two : Bool)
    {A : Θ → AffineParameters (3 + h)} (hA : Measurable A) (e : ℝ)
    {δ r l α j θ C : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hl : 0 < l) (hα : 0 < α)
    (hj : 0 < j) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hC : 0 ≤ C)
    (hw : W.positive) (hguard : W.guard r l α j θ)
    (μ : Measure Ω) [SFinite μ] (ν : Measure Θ) [SFinite ν] (T : Set Θ)
    {E : Set (Ω × Θ)} (hE : MeasurableSet E)
    {obs : (Ω × Θ) × Plane → SignedJointOutput h hd} (hobs : Measurable obs)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hden : ∀ y ∈ closedBall 0 W.centerBound, ∀ w : Θ × SignedJointOutput h hd → ℝ≥0∞,
      Measurable w → (∫⁻ z in E, w (z.2, obs (z, y)) ∂μ.prod ν) ≤
        signedJointDensity C δ r j (α ^ 2) 1 * ∫⁻ v, w v ∂(ν.restrict T).prod volume) :
    let B := W.affineMajorant hd two A δ r l α j e E obs ε
    Measurable B ∧ (∀ z ∈ E, ∀ b, SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
      (fun n y ↦ W.affineHeight hd two (A z.2) δ r l α j e (ε n) y (obs (z, y))) b → b ≤ B z) ∧
      (∫⁻ z, B z ∂μ.prod ν) ≤ ν T * W.budget (h := h) hd two C δ r l α j θ :=
  W.affineMajorantAtScale_mean hd two hA e zero_lt_one hδ hr hl hα hj hθ hθ₁ hC hw hguard
    μ ν T hE hobs ε hε hden

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
