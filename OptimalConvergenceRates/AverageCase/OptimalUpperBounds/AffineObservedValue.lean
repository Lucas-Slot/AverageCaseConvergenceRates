import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationCoordinates

/-! # The observed section value in moving affine coordinates

The forward frame entries are free real parameters. The section value extends
to this whole parameter space, where the closed-sublevel projection and the
full-jet Hessian give joint Borel measurability. -/

noncomputable section

open Set Metric MeasureTheory Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def affineObservationSublevel {h d : ℕ} (u : MovingParameters (3 + h) d)
    (x : Fin 2 → ℝ) (sc hc b : ℝ) : Prop :=
  let z := movingTaylorBlock (q := 2 * d) u
  let e := jetCoordinatesEquiv (n := 3 + h) (le_rfl : 2 * d ≤ 2 * d)
  let g := fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (e z).val)) 0
  ∃ w : RealFlagBlock h, let v := mulVec u.2.2 (flagRealPacking h w)
    ‖w.1‖ ≤ sc ∧ g (0, w.2) (0, w.2) ≤ hc ∧ physicalTiltMultiplier d u.2.1 v • w.1 = x ∧
      affineProjectiveValue u.1 (u.2.1 + v) ≤ b

theorem affineObservationSublevel_frame {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (x : Fin 2 → ℝ) (sc hc b : ℝ) :
    affineObservationSublevel (F, (frameParameters p U).1) x sc hc b ↔
      rawSectionSublevel p U F (fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (fullProjectiveJet p U F).val)) 0)
        x sc hc b := by
  let e := jetCoordinatesEquiv (n := 3 + h) (le_rfl : 2 * d ≤ 2 * d)
  have he : e (movingTaylorBlock (F, (frameParameters p U).1)) = fullProjectiveJet p U F := by
    rw [movingTaylorBlock_eq le_rfl, ← fullTaylorCoordinates_apply]
    exact e.apply_symm_apply _
  simp only [affineObservationSublevel, show jetCoordinatesEquiv (n := 3 + h) le_rfl = e from rfl, he]
  change (∃ w : RealFlagBlock h, _) ↔ _
  unfold rawSectionSublevel
  apply exists_congr
  intro w
  change (_ ∧ _ ∧ physicalTiltMultiplier d p ((observationMatrixOf U).mulVec (flagRealPacking h w)) • w.1 = x ∧
    affineProjectiveValue F (p + (observationMatrixOf U).mulVec (flagRealPacking h w)) ≤ b) ↔ _
  rw [observationMatrixOf_mulVec]

theorem measurableSet_affineObservationSublevel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {h d : ℕ} {u : X → MovingParameters (3 + h) d}
    {x : X → Fin 2 → ℝ} {sc hc b : X → ℝ} (hu : Continuous u) (hx : Continuous x)
    (hsc : Continuous sc) (hhc : Continuous hc) (hb : Continuous b) :
    MeasurableSet {y | affineObservationSublevel (u y) (x y) (sc y) (hc y) (b y)} := by
  let e := jetCoordinatesEquiv (n := 3 + h) (le_rfl : 2 * d ≤ 2 * d)
  let g (t : X) := fderiv ℝ (fderiv ℝ (packedFlagJet (h := h)
    (e (movingTaylorBlock (u t))).val)) 0
  have hg : Continuous g := (continuous_coordinate_hessian h d).comp
    ((continuous_movingTaylorBlock (3 + h) d (2 * d)).comp hu)
  let v (z : X × RealFlagBlock h) := mulVec (u z.1).2.2 (flagRealPacking h z.2)
  have hpack := (flagRealPacking h).toContinuousLinearEquiv.continuous.comp
    (continuous_snd (X := X) (Y := RealFlagBlock h))
  have hu' := hu.comp (continuous_fst (X := X) (Y := RealFlagBlock h))
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    change Continuous (fun z : X × RealFlagBlock h ↦
      ∑ j, (u z.1).2.2 i j * (flagRealPacking h z.2) j)
    apply continuous_finsetSum
    intro j _
    exact ((continuous_apply j).comp ((continuous_apply i).comp hu'.snd.snd)).mul
      ((continuous_apply j).comp hpack)
  have htilt : Continuous (fun z ↦ physicalTiltMultiplier d (u z.1).2.1 (v z)) := by
    unfold physicalTiltMultiplier
    apply continuous_const.sub
    exact (Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)).pow _
  have hw : Continuous (fun z : X × RealFlagBlock h ↦ ((0 : Fin 2 → ℝ), z.2.2)) :=
    continuous_const.prodMk continuous_snd.snd
  apply measurable_exists_closed (C := {z : X × RealFlagBlock h |
    ‖z.2.1‖ ≤ sc z.1 ∧ g z.1 (0, z.2.2) (0, z.2.2) ≤ hc z.1 ∧
    physicalTiltMultiplier d (u z.1).2.1 (v z) • z.2.1 = x z.1 ∧
    affineProjectiveValue (u z.1).1 ((u z.1).2.1 + v z) ≤ b z.1})
  exact (isClosed_le continuous_snd.fst.norm (hsc.comp continuous_fst)).inter
    ((isClosed_le (((hg.comp continuous_fst).clm_apply hw).clm_apply hw)
      (hhc.comp continuous_fst)).inter
    ((isClosed_eq (htilt.smul continuous_snd.fst) (hx.comp continuous_fst)).inter
    (isClosed_le (continuous_projective_sample hu'.fst (hu'.snd.fst.add hv)) (hb.comp continuous_fst))))

def affineObservedValue {h d : ℕ} (u : MovingParameters (3 + h) d)
    (x : Fin 2 → ℝ) (sc hc : ℝ) : ℝ := (rationalThreshold (affineObservationSublevel u x sc hc)).toReal

theorem affineObservedValue_frame {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (x : Fin 2 → ℝ) (sc hc : ℝ) :
    affineObservedValue (F, (frameParameters p U).1) x sc hc =
      rawObservedValue p U F (fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (fullProjectiveJet p U F).val)) 0)
        x sc hc := by
  unfold affineObservedValue rawObservedValue
  congr 2
  funext b
  exact propext (affineObservationSublevel_frame p U F x sc hc b)

theorem measurable_affineObservedValue {h d : ℕ} (sc hc : ℝ) :
    Measurable (fun z : MovingParameters (3 + h) d × (Fin 2 → ℝ) ↦ affineObservedValue z.1 z.2 sc hc) :=
  measurable_ereal_toReal.comp (measurable_rationalThreshold fun q ↦
    measurableSet_affineObservationSublevel continuous_fst continuous_snd continuous_const continuous_const
      (continuous_const (y := (q : ℝ))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
