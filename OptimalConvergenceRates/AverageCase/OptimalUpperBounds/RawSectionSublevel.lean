import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRawHardAxes

/-! # The real stationary value in original physical coordinates

For a fixed soft target, minimize the original objective over the exact tilt equation
and a hard Hessian sublevel. These constraints refer only to finite-dimensional real
data. Projecting on successively larger closed balls gives Borel objective sublevels. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem measurable_exists_closed {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [ProperSpace E]
    {C : Set (X × E)} (hC : IsClosed C) : MeasurableSet {x | ∃ e, (x, e) ∈ C} := by
  let B (n : ℕ) := closedBall (0 : E) (n : ℝ)
  let S (n : ℕ) := Prod.fst '' {z : X × B n | (z.1, (z.2 : E)) ∈ C}
  have hs (n : ℕ) : IsClosed (S n) := by
    let _ : CompactSpace (B n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isClosedMap_fst_of_compactSpace _ (hC.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have he : {x | ∃ e, (x, e) ∈ C} = ⋃ n, S n := by
    ext x
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖e‖
      exact mem_iUnion.mpr ⟨n, (x, ⟨e, mem_closedBall_zero_iff.mpr hn⟩), he, rfl⟩
    · rintro hx
      obtain ⟨n, ⟨x, e⟩, he, rfl⟩ := mem_iUnion.mp hx
      exact ⟨e, he⟩
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (hs n).measurableSet

theorem continuous_projective_sample {X : Type*} [TopologicalSpace X] {n d : ℕ}
    {F : X → Form (n + 1) (2 * d)} {v : X → Fin n → ℝ} (hF : Continuous F)
    (hv : Continuous v) : Continuous fun x ↦ affineProjectiveValue (F x) (v x) := by
  unfold affineProjectiveValue
  apply Continuous.div _ (by fun_prop) (fun x ↦ by positivity)
  change Continuous (fun x ↦ MvPolynomial.eval (v x)
    (∑ i, MvPolynomial.monomial (tangentExponent i) (F x i)))
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  fun_prop

def rawSectionSublevel {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (g : RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ)
    (x : Fin 2 → ℝ) (S H b : ℝ) : Prop :=
  ∃ z : RealFlagBlock h, ‖z.1‖ ≤ S ∧ g (0, z.2) (0, z.2) ≤ H ∧
    physicalTiltMultiplier d p (U (flagRealPacking h z)) • z.1 = x ∧
    affineProjectiveValue F (p + U (flagRealPacking h z)) ≤ b

/-- All input data, including the hard Hessian, may vary with the sample. -/
theorem measurableSet_rawSectionSublevel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    {F : X → Form ((3 + h) + 1) (2 * d)}
    {g : X → RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ} {x : X → Fin 2 → ℝ}
    {S H b : X → ℝ} (hF : Continuous F) (hg : Continuous g) (hx : Continuous x)
    (hS : Continuous S) (hH : Continuous H) (hb : Continuous b) :
    MeasurableSet {y | rawSectionSublevel p U (F y) (g y) (x y) (S y) (H y) (b y)} := by
  let v (z : X × RealFlagBlock h) := U (flagRealPacking h z.2)
  have hv : Continuous v := U.toContinuousLinearEquiv.continuous.comp
    ((flagRealPacking h).toContinuousLinearEquiv.continuous.comp continuous_snd)
  have htilt : Continuous (fun z ↦ physicalTiltMultiplier d p (v z)) := by
    unfold physicalTiltMultiplier
    apply continuous_const.sub
    exact (Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ by positivity)).pow _
  have hw : Continuous (fun z : X × RealFlagBlock h ↦ ((0 : Fin 2 → ℝ), z.2.2)) :=
    continuous_const.prodMk continuous_snd.snd
  apply measurable_exists_closed (C := {z : X × RealFlagBlock h |
    ‖z.2.1‖ ≤ S z.1 ∧ g z.1 (0, z.2.2) (0, z.2.2) ≤ H z.1 ∧
    physicalTiltMultiplier d p (v z) • z.2.1 = x z.1 ∧
    affineProjectiveValue (F z.1) (p + v z) ≤ b z.1})
  exact (isClosed_le continuous_snd.fst.norm (hS.comp continuous_fst)).inter
    ((isClosed_le (((hg.comp continuous_fst).clm_apply hw).clm_apply hw)
      (hH.comp continuous_fst)).inter
    ((isClosed_eq (htilt.smul continuous_snd.fst) (hx.comp continuous_fst)).inter
    (isClosed_le (continuous_projective_sample (hF.comp continuous_fst)
      (continuous_const.add hv)) (hb.comp continuous_fst))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
