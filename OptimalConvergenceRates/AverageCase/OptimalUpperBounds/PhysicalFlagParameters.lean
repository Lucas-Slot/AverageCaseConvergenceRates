import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagWidths
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingFlagIncidence
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConditionedChartFrames

/-! Lebesgue sampling of the center and the adapted frame columns in chart coordinates. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def flagAxisEquiv (h : ℕ) : FlagAxis h ≃ Fin (3+h) :=
  (Equiv.sumAssoc (Fin 2) Unit (Fin h)).symm.trans
    ((Equiv.sumCongr (((Equiv.refl (Fin 2)).sumCongr finOneEquiv.symm).trans finSumFinEquiv)
      (Equiv.refl (Fin h))).trans finSumFinEquiv)

abbrev PhysicalFlagSample (h : ℕ) := Option (FlagAxis h) → FlagAxis h → ℝ

def physicalFlagParameters {h : ℕ} (u : PhysicalFlagSample h) : AffineParameters (3+h) :=
  (fun i ↦ u none ((flagAxisEquiv h).symm i),
    fun i j ↦ u (some ((flagAxisEquiv h).symm j)) ((flagAxisEquiv h).symm i))

theorem continuous_physicalFlagParameters (h : ℕ) : Continuous (@physicalFlagParameters h) := by
  apply Continuous.prodMk
  · exact continuous_pi (fun i ↦ (continuous_apply _).comp (continuous_apply _))
  · exact continuous_pi (fun i ↦ continuous_pi (fun j ↦ (continuous_apply _).comp (continuous_apply _)))

def physicalFlagDomain (h : ℕ) (B : ℝ) : Set (PhysicalFlagSample h) :=
  closedBall 0 B ∩ (physicalFlagParameters ⁻¹' conditionedCharts (3+h) B)

theorem physicalFlagDomain_compact (h : ℕ) (B : ℝ) : IsCompact (physicalFlagDomain h B) :=
  (isCompact_closedBall (0 : PhysicalFlagSample h) B).inter_right
    ((conditionedCharts_compact _ _).isClosed.preimage (continuous_physicalFlagParameters h))

def flagSamplingBox (h : ℕ) (c r a : ℝ) : Set (PhysicalFlagSample h) :=
  univ.pi (fun j ↦ rectangularBox (fun i ↦ c*samplingWidth r a j i))

/-- The probability of forms admitting a volume-preserving translated sampling box
with the prescribed cubic inequalities. This formulation quantifies over witnesses
without choosing a measurable point or a measurable frame. -/
theorem physical_flag_box_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {B A c : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r a : ℝ), 0 < r → 0 < a →
      let E := sampledFlagJetSet hd (physicalFlagDomain h B) physicalFlagParameters (max B (B^2)) A r a
      law ((3+h)+1) (2*d) {G | ∃ (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
        (base : PhysicalFlagSample h), |LinearMap.det W.symm.toLinearMap| = 1 ∧
        ∀ u ∈ flagSamplingBox h c r a, (G,fun j ↦ base j + W (u j)) ∈ E} ≤
        ENNReal.ofReal (C*r^14*a^14) := by
  let K := physicalFlagDomain h B
  have hK := physicalFlagDomain_compact h B
  obtain ⟨C,hC,H⟩ := moving_flag_incidence hd (volume : Measure (PhysicalFlagSample h)) hK.measurableSet
    hK.measure_ne_top (continuous_physicalFlagParameters h).measurable (max B (B^2)) A c hA hc
    (fun t ht ↦ conditionedCharts_frame hB ht.2)
  refine ⟨C,hC,?_⟩
  intro r a hr ha E
  apply H r a hr ha
  intro G hG
  obtain ⟨W,base,hW,hin⟩ := hG
  have hE := measurableSet_sampledFlagJetSet hd hK.measurableSet
    (continuous_physicalFlagParameters h).measurable (max B (B^2)) A r a
  have hvol := affine_sample_thickness W hW base (flagSamplingBox h c r a) (Prod.mk G ⁻¹' E)
    (hE.preimage (measurable_const.prodMk measurable_id)) hin
  apply le_trans _ hvol
  have hv := flag_sampling_volume h hr.le ha hc.le
  change (volume (flagSamplingBox _ c r a)).toReal = _ at hv
  rw [← hv]
  exact ENNReal.ofReal_toReal_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
