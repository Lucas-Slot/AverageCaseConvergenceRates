import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineObservedValue
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedObservation

/-! # Joint signed observations for a sampled affine frame -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.QuarticConvergence OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def affineSignedProfile {h d : ℕ} (u : MovingParameters (3 + h) d)
    (r δ j A e sc hc : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  2 / (δ ^ 2 * A * r ^ 4) * (affineObservedValue u ((δ * r / j) • signedFifthDirection j e x)
    sc hc - spherePolyMin u.1.toMvPolynomial)

theorem measurable_affineSignedProfile {h d : ℕ} (r δ j A e sc hc : ℝ) :
    Measurable fun z : MovingParameters (3 + h) d × (Fin 2 → ℝ) ↦
      affineSignedProfile z.1 r δ j A e sc hc z.2 := by
  have hdir : Continuous (signedFifthDirection j e) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [signedFifthDirection] <;> fun_prop
  have hm := (continuous_sample_min (D := 2 * d) (show 0 < (3 + h) + 1 by omega)).measurable
  have hw : Measurable (fun z : MovingParameters (3 + h) d × (Fin 2 → ℝ) ↦
      (z.1, (δ * r / j) • signedFifthDirection j e z.2)) :=
    measurable_fst.prodMk ((hdir.measurable.comp measurable_snd).const_smul (δ * r / j))
  have hv := (measurable_affineObservedValue (h := h) (d := d) sc hc).comp hw
  exact measurable_const.mul (hv.sub (hm.comp (measurable_fst.comp measurable_fst)))

theorem affineSignedProfile_frame {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (r δ j A e sc hc : ℝ) :
    affineSignedProfile (F, (frameParameters p U).1) r δ j A e sc hc =
      rawSignedProfile p U F r δ j A e sc hc := by
  funext x
  simp only [affineSignedProfile, rawSignedProfile, affineObservedValue_frame]

def affineSignedObservation {h d : ℕ} (hd : 4 ≤ 2 * d) (u : MovingParameters (3 + h) d)
    (r δ j A e sc hc L : ℝ) (z : Fin 2 → ℝ) : SignedJointOutput h hd :=
  let i := slopeIndexEquiv (by omega : 1 ≤ 2 * d) (softFlagEmbedding h)
  let b := splitAfterSlopes hd (softFlagEmbedding h) (splitTiltJet i (movingTaylorBlock u)).2
  signedTaylorObservation hd b.2 (affineSignedProfile u r δ j A e sc hc) L z

theorem affineSignedObservation_frame {h d : ℕ} (hd : 4 ≤ 2 * d) (p : Fin (3 + h) → ℝ)
    (U : ChartFrame (3 + h)) (F : Form ((3 + h) + 1) (2 * d)) (r δ j A e sc hc L : ℝ) (z : Fin 2 → ℝ) :
    affineSignedObservation hd (F, (frameParameters p U).1) r δ j A e sc hc L z =
      rawSignedObservation hd p U F r δ j A e sc hc L z := by
  simp only [affineSignedObservation, rawSignedObservation, affineSignedProfile_frame,
    slopeNonlinearBlocks, slopeFiberCoordinates, movingTaylorBlock_eq le_rfl]

theorem measurable_affineSignedObservation {h d : ℕ} (hd : 4 ≤ 2 * d) (r δ j A e sc hc L : ℝ) :
    Measurable fun z : MovingParameters (3 + h) d × (Fin 2 → ℝ) ↦
      affineSignedObservation hd z.1 r δ j A e sc hc L z.2 := by
  let f (u : MovingParameters (3 + h) d) := affineSignedProfile u r δ j A e sc hc
  have hf : Measurable (Function.uncurry f) := measurable_affineSignedProfile r δ j A e sc hc
  let i := slopeIndexEquiv (by omega : 1 ≤ 2 * d) (softFlagEmbedding h)
  have hb := measurable_snd.comp ((splitAfterSlopes hd (softFlagEmbedding h)).measurable.comp
    (measurable_snd.comp ((splitTiltJet i).measurable.comp (continuous_movingTaylorBlock (3 + h) d (2 * d)).measurable)))
  exact measurable_signedTaylorObservation hd hb hf L

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
