import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationClosed

/-! Borel physical observation domains jointly in the form, center and forward frame.
The projected witnesses consist of a shell radius, its reciprocal, and the forward and
inverse hard matrices. Exhaustion by compact finite-dimensional balls gives a Borel projection. -/

noncomputable section

open Set Metric MeasureTheory Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev PhysicalObservationInput (h d : ℕ) :=
  Form ((3 + h) + 1) (2 * d) × (Fin (3 + h) → ℝ) × ObservationMatrix (3 + h)

private abbrev ObservationWitness (h : ℕ) :=
  ℝ × ℝ × (HardFlagAxis h → HardFlagAxis h → ℝ) × (HardFlagAxis h → HardFlagAxis h → ℝ)

private def observationWitnessTests {h d : ℕ} (δ r l K Z S M V : ℝ)
    (x : PhysicalObservationInput h d) (y : ObservationWitness h) : Prop :=
  let a := y.1
  let b := y.2.1
  let N : ObservationHardMatrix h := y.2.2.1
  let I : ObservationHardMatrix h := y.2.2.2
  let T := observationFrameMatrix x.2.2 a δ N
  let D := realObservationData x.1 x.2.1 T (2 / δ ^ 2 * b ^ 4)
  l ≤ a ∧ a ≤ 2 * l ∧ a * b = 1 ∧
  (∀ w, I.mulVec (N.mulVec w) = w) ∧ (∀ w, N.mulVec (I.mulVec w) = w) ∧
  (∀ w, ‖N.mulVec w‖ ≤ K * a * ‖w‖) ∧ (∀ i j, |T i j| ≤ Z) ∧ observationJetTests D (r * b) S M V

/-- Borel extension to arbitrary forward frame matrices, including singular matrices. -/
def physicalObservationMatrixDomain (h d : ℕ) (δ r l K Z S M V : ℝ) : Set (PhysicalObservationInput h d) :=
  {x | ∃ y : ObservationWitness h, observationWitnessTests δ r l K Z S M V x y}

theorem measurableSet_physicalObservationMatrixDomain (h d : ℕ) (δ r l K Z S M V : ℝ) :
    MeasurableSet (physicalObservationMatrixDomain h d δ r l K Z S M V) := by
  let Y := PhysicalObservationInput h d × ObservationWitness h
  let a (z : Y) := z.2.1
  let b (z : Y) := z.2.2.1
  let N (z : Y) : ObservationHardMatrix h := z.2.2.2.1
  let I (z : Y) : ObservationHardMatrix h := z.2.2.2.2
  let T (z : Y) := observationFrameMatrix z.1.2.2 (a z) δ (N z)
  let A (z : Y) := realObservationData z.1.1 z.1.2.1 (T z) (2 / δ ^ 2 * (b z) ^ 4)
  have ha : Continuous a := continuous_snd.fst
  have hb : Continuous b := continuous_snd.snd.fst
  have hN : Continuous N := continuous_snd.snd.snd.fst
  have hI : Continuous I := continuous_snd.snd.snd.snd
  have hT : Continuous T := observationFrameMatrix_continuous ha continuous_fst.snd.snd hN δ
  have hA : Continuous A := realObservationData_continuous continuous_fst.fst continuous_fst.snd.fst
    hT (continuous_const.mul (hb.pow 4))
  have hm {B : Y → ObservationHardMatrix h} {v : Y → HardFlagAxis h → ℝ} (hB : Continuous B)
      (hv : Continuous v) : Continuous (fun z ↦ (B z).mulVec (v z)) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  apply measurable_exists_closed (C := {z : Y | observationWitnessTests δ r l K Z S M V z.1 z.2})
  apply (isClosed_le continuous_const ha).inter
  apply (isClosed_le ha continuous_const).inter
  apply (isClosed_eq (ha.mul hb) continuous_const).inter
  apply (observation_closed_forall fun v ↦ isClosed_eq (hm hI (hm hN continuous_const)) continuous_const).inter
  apply (observation_closed_forall fun v ↦ isClosed_eq (hm hN (hm hI continuous_const)) continuous_const).inter
  apply (observation_closed_forall fun v ↦ isClosed_le (hm hN continuous_const).norm
    ((continuous_const.mul ha).mul continuous_const)).inter
  apply (observation_closed_forall fun i ↦ observation_closed_forall fun j ↦ isClosed_le
    ((continuous_apply j).comp ((continuous_apply i).comp hT)).abs continuous_const).inter
  exact isClosed_observationJetTests hA (continuous_const.mul hb)
    (fun z v ↦ realObservationData_denominator _ _ _ _ v) S M V

theorem mem_physicalObservationMatrixDomain_iff {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {δ r l : ℝ} (hδ : δ ≠ 0) (hr : 0 ≤ r)
    (hl : 0 < l) (K Z S M V : ℝ) :
    (F, p, observationMatrixOf U) ∈ physicalObservationMatrixDomain h d δ r l K Z S M V ↔
      F ∈ physicalObservationDomain p U hδ r l K Z S M V := by
  constructor
  · rintro ⟨⟨a, b, N, I⟩, hla, hal, hab, hleft, hright, hN, hT, hJ⟩
    have ha := hl.trans_le hla
    have hb : b = a⁻¹ := by field_simp; linarith only [hab]
    let E := hardFrameOfObservationMatrices N I hleft hright
    have he (v) : Matrix.mulVec N v = E v := rfl
    have ht := observationFrameMatrix_eq U ha.ne' hδ E N he
    have hm : 2 / δ ^ 2 * b ^ 4 = 2 / (δ ^ 2 * a ^ 4) := by rw [hb]; field_simp
    refine ⟨a, ha, E, hla, hal, (observationJetTests_iff F p U ha hδ E hr K Z S M V).mpr ?_⟩
    refine ⟨hN, ?_, ?_⟩
    · change ∀ i j, |observationMatrixOf (physicalObservationFrame U ha.ne' hδ E) i j| ≤ Z
      rw [← ht]
      exact hT
    · change observationJetTests (realObservationData F p
        (observationFrameMatrix (observationMatrixOf U) a δ N) (2 / δ ^ 2 * b ^ 4)) (r * b) S M V at hJ
      rw [ht, hm, hb, ← div_eq_mul_inv r a] at hJ
      exact hJ
  · rintro ⟨a, ha, N, hla, hal, htests⟩
    let A := observationMatrixOf N
    let I := observationMatrixOf N.symm
    have he (v) : A.mulVec v = N v := observationMatrixOf_mulVec N v
    have hi (v) : I.mulVec v = N.symm v := observationMatrixOf_mulVec N.symm v
    have ht := observationFrameMatrix_eq U ha.ne' hδ N A he
    have hm : 2 / δ ^ 2 * (a⁻¹) ^ 4 = 2 / (δ ^ 2 * a ^ 4) := by field_simp
    obtain ⟨hN, hT, hJ⟩ := (observationJetTests_iff F p U ha hδ N hr K Z S M V).mp htests
    refine ⟨(a, a⁻¹, A, I), hla, hal, mul_inv_cancel₀ ha.ne', ?_, ?_, ?_, ?_, ?_⟩
    · intro v; rw [hi, he, LinearEquiv.symm_apply_apply]
    · intro v; rw [he, hi, LinearEquiv.apply_symm_apply]
    · simpa only [he] using hN
    · change ∀ i j, |observationFrameMatrix (observationMatrixOf U) a δ A i j| ≤ Z
      rw [ht]
      exact hT
    · change observationJetTests (realObservationData F p
        (observationFrameMatrix (observationMatrixOf U) a δ A) (2 / δ ^ 2 * (a⁻¹) ^ 4))
        (r * a⁻¹) S M V
      rw [ht, hm, ← div_eq_mul_inv r a]
      exact hJ

/-- The pullback is measurable even for merely measurable coefficient maps, centers,
and forward frame entries. -/
theorem measurableSet_physicalObservationDomain_family {X : Type*} [MeasurableSpace X] {h d : ℕ}
    {F : X → Form ((3 + h) + 1) (2 * d)} {p : X → Fin (3 + h) → ℝ} {U : X → ChartFrame (3 + h)}
    (hF : Measurable F) (hp : Measurable p) (hU : Measurable (fun x ↦ observationMatrixOf (U x)))
    {δ r l : ℝ} (hδ : δ ≠ 0) (hr : 0 ≤ r) (hl : 0 < l) (K Z S M V : ℝ) :
    MeasurableSet {x | F x ∈ physicalObservationDomain (p x) (U x) hδ r l K Z S M V} := by
  let q (x : X) : PhysicalObservationInput h d := (F x, p x, observationMatrixOf (U x))
  have he : {x | F x ∈ physicalObservationDomain (p x) (U x) hδ r l K Z S M V} =
      q ⁻¹' physicalObservationMatrixDomain h d δ r l K Z S M V := by
    ext x
    exact (mem_physicalObservationMatrixDomain_iff (F x) (p x) (U x) hδ hr hl K Z S M V).symm
  rw [he]
  exact (measurableSet_physicalObservationMatrixDomain h d δ r l K Z S M V).preimage
    (hF.prodMk (hp.prodMk hU))

theorem measurableSet_physicalObservationDomain {h d : ℕ} (p : Fin (3 + h) → ℝ)
    (U : ChartFrame (3 + h)) {δ r l : ℝ} (hδ : δ ≠ 0) (hr : 0 ≤ r) (hl : 0 < l)
    (K Z S M V : ℝ) : MeasurableSet (physicalObservationDomain (d := d) p U hδ r l K Z S M V) :=
  measurableSet_physicalObservationDomain_family measurable_id measurable_const measurable_const
    hδ hr hl K Z S M V

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
