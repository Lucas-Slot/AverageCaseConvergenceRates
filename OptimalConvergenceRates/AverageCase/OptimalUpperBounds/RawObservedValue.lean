import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSectionSublevel

/-! # A Borel realization of the physical section value

Take the infimum of all feasible rational objective thresholds in the extended reals.
Whenever the sublevels have a real minimum, this recovers its value exactly. -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def rationalThreshold (P : ℝ → Prop) : EReal := by
  classical
  exact ⨅ q : ℚ, if P q then ((q : ℝ) : EReal) else ⊤

theorem measurable_rationalThreshold {X : Type*} [MeasurableSpace X] {P : X → ℝ → Prop}
    (hP : ∀ q : ℚ, MeasurableSet {x | P x q}) : Measurable fun x ↦ rationalThreshold (P x) := by
  classical
  apply Measurable.iInf
  intro q
  exact Measurable.ite (hP q) measurable_const measurable_const

private theorem threshold_eq {P : ℝ → Prop} {v : ℝ} (h : ∀ b, P b ↔ v ≤ b) :
    rationalThreshold P = v := by
  classical
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q, hq, hq'⟩ := EReal.exists_rat_btwn_of_lt hlt
    have hp := (h (q : ℝ)).mpr (EReal.coe_lt_coe_iff.mp hq).le
    have hi := iInf_le (fun q : ℚ ↦ if P q then ((q : ℝ) : EReal) else ⊤) q
    rw [if_pos hp] at hi
    exact hq'.not_ge hi
  · apply le_iInf
    intro q
    split_ifs with hp
    · exact EReal.coe_le_coe_iff.mpr ((h _).mp hp)
    · exact le_top

/-- The measured physical section value, extended to every form and soft target. -/
def rawObservedValue {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (F : Form ((3 + h) + 1) (2 * d)) (g : RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ)
    (x : Fin 2 → ℝ) (S H : ℝ) : ℝ := (rationalThreshold (rawSectionSublevel p U F g x S H)).toReal

theorem rawObservedValue_eq {h d : ℕ} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {g : RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ}
    {x : Fin 2 → ℝ} {S H v : ℝ} (hv : ∀ b, rawSectionSublevel p U F g x S H b ↔ v ≤ b) :
    rawObservedValue p U F g x S H = v := by
  simp only [rawObservedValue, threshold_eq hv, EReal.toReal_coe]

theorem measurable_rawObservedValue {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    {F : X → Form ((3 + h) + 1) (2 * d)}
    {g : X → RealFlagBlock h →L[ℝ] RealFlagBlock h →L[ℝ] ℝ} {x : X → Fin 2 → ℝ}
    {S H : X → ℝ} (hF : Continuous F) (hg : Continuous g) (hx : Continuous x)
    (hS : Continuous S) (hH : Continuous H) :
    Measurable fun y ↦ rawObservedValue p U (F y) (g y) (x y) (S y) (H y) := by
  exact measurable_ereal_toReal.comp (measurable_rationalThreshold fun q ↦
    measurableSet_rawSectionSublevel p U hF hg hx hS hH (continuous_const (y := (q : ℝ))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
