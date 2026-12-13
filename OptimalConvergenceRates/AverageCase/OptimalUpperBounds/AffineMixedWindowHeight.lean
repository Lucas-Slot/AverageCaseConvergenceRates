import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineDenominatorWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowBudget

/-! Joint Borel measurability of the real-well height in sampled flags and observed jets. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_affineMixedRealWellHeight {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    {A : Ω → AffineParameters (3 + h)} (hA : Measurable A)
    {O : Ω → MixedWellOutput h hd} (hO : Measurable O)
    (j e H l B₀ ε η D B P K R τ ξ s : ℝ)
    {Y : Set (VerticalFlagComplement h hd → ℝ)} (hY : MeasurableSet Y) :
    Measurable (fun ω ↦ mixedRealWellHeight hd two (affineRationalDenominator d (A ω)) j e H l
      B₀ ε η D B P K R τ ξ s Y (O ω)) := by
  let W := {w : Ω × (Fin 2 → ℝ) | (O w.1, w.2) ∈
    mixedRealWellTest hd (affineRationalDenominator d (A w.1)) j e H l B₀ ε η Y}
  have ho : Measurable (fun w : Ω × (Fin 2 → ℝ) ↦ O w.1) := hO.comp measurable_fst
  have hb := measurable_fst.comp ho
  have hq := measurable_fst.comp (measurable_snd.comp ho)
  have hm := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ho))
  have hu : Measurable (signedFifthDirection j e) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact (measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1))
    · exact measurable_pi_apply 1
  have hD₀ : MeasurableDenominatorCoefficients
      (fun w : Ω × (Fin 2 → ℝ) ↦ affineRationalDenominator d (A w.1)) :=
    fun hv i ↦ measurable_affineDenominator_parabola_coeff d i (hA.comp measurable_fst) hv
      measurable_const
  have hw : MeasurableSet W :=
    (hY.preimage hb).inter (((measurableSet_mixedHardAdmissible hd _ H l).preimage hb).inter
      ((measurableSet_le measurable_const (continuous_abs.measurable.comp
        ((measurable_pi_apply 0).comp hq))).inter
        (measurableSet_mixedFifthWindow_family hd hD₀ _ hb (hu.comp measurable_snd) hm l B₀ ε)))
  exact measurable_realWindowHeight two
    (measurable_fst.comp (measurable_snd.comp hO))
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hO))) hw D B P K R τ ξ s

def RealWellMeasuredWindow.affineHeightAtScale {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (A : AffineParameters (3 + h)) (ℓ δ r l α j e ε : ℝ)
    (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) : ℝ≥0∞ :=
  W.denominatorHeightAtScale hd two (affineRationalDenominator d A) ℓ δ r l α j e ε y z

def RealWellMeasuredWindow.affineHeight {h d : ℕ} (W : RealWellMeasuredWindow) (hd : 4 ≤ 2 * d)
    (two : Bool) (A : AffineParameters (3 + h)) (δ r l α j e ε : ℝ)
    (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) : ℝ≥0∞ :=
  W.affineHeightAtScale hd two A 1 δ r l α j e ε y z

theorem RealWellMeasuredWindow.affineHeight_frame {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (δ r l α j e ε : ℝ) (y : Fin 2 → ℝ) (z : SignedJointOutput h hd) :
    W.affineHeight hd two (frameParameters p U).1 δ r l α j e ε y z =
      W.height hd two p U δ r l α j e ε y z := rfl

theorem RealWellMeasuredWindow.measurable_affineHeightAtScale {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) {A : Ω → AffineParameters (3 + h)} (hA : Measurable A)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (δ r l α j e ε : ℝ) {y : Ω → Fin 2 → ℝ} (hy : Measurable y) {z : Ω → SignedJointOutput h hd}
    (hz : Measurable z) :
    Measurable (fun ω ↦ W.affineHeightAtScale hd two (A ω) ℓ δ r l α j e ε (y ω) (z ω)) :=
  (measurable_affineMixedRealWellHeight hd two hA
    ((signed_mixed_output_map h d hd hℓ).1.comp (hy.prodMk hz))
    j e W.hardBound l W.fifthBound (W.fifthWidth * (r / (l * j))) ((1 / 2 : ℝ) / 2)
    W.derivativeBound W.shallowBound W.centerBound W.heightBound W.transverseRadius
    (W.scale * ℓ * r / (l * α * j ^ 3)) (W.thickness * ε) W.separation
    (show MeasurableSet (retainedFlagWindow h hd r l W.flagBound W.retainedBound)
      from measurableSet_Icc)).const_mul _

theorem RealWellMeasuredWindow.measurable_affineHeight {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2 * d) (two : Bool) {A : Ω → AffineParameters (3 + h)} (hA : Measurable A)
    (δ r l α j e ε : ℝ) {y : Ω → Fin 2 → ℝ} (hy : Measurable y) {z : Ω → SignedJointOutput h hd}
    (hz : Measurable z) :
    Measurable (fun ω ↦ W.affineHeight hd two (A ω) δ r l α j e ε (y ω) (z ω)) :=
  W.measurable_affineHeightAtScale hd two hA zero_lt_one δ r l α j e ε hy hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
