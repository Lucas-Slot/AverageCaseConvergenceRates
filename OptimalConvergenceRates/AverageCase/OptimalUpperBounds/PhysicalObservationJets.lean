import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationTests

/-! Continuity of the first and second fiber jets in all physical parameters.
For this argument the coefficients, forward frame, center, scalar multiplier and
subtracted minimum are independent complex coordinates. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev ObservationMatrix (n : ℕ) := Fin n → Fin n → ℝ
abbrev ComplexObservationData (h d : ℕ) :=
  (MonomialIndex ((3 + h) + 1) (2 * d) → ℂ) × (Fin (3 + h) → ℂ) ×
    (Fin (3 + h) → Fin (3 + h) → ℂ) × ℂ × ℂ

def observationDataPoint {h d : ℕ} (a : ComplexObservationData h d) (z : ObservationBlock h)
    (i : Fin (3 + h)) := a.2.1 i + ∑ j, a.2.2.1 i j * packFlagProduct h z j

def observationDataNumerator {h d : ℕ} (a : ComplexObservationData h d) (z : ObservationBlock h) :=
  ∑ e, a.1 e * ∏ i : Fin (3 + h), observationDataPoint a z i ^ (e.val i.castSucc).val

def observationDataDenominator {h d : ℕ} (a : ComplexObservationData h d) (z : ObservationBlock h) :=
  chartDenominator (observationDataPoint a z)

def observationDataValue {h d : ℕ} (a : ComplexObservationData h d) (z : ObservationBlock h) :=
  a.2.2.2.1 * (observationDataNumerator a z / observationDataDenominator a z ^ d - a.2.2.2.2)

private theorem dataPoint_contDiff {h d : ℕ} :
    ContDiff ℂ 2 (Function.uncurry (@observationDataPoint h d)) := by
  unfold Function.uncurry observationDataPoint
  fun_prop

theorem observationDataDenominator_continuous {h d : ℕ} :
    Continuous (Function.uncurry (@observationDataDenominator h d)) := by
  have hp := (dataPoint_contDiff (h := h) (d := d)).continuous
  change Continuous (fun z : ComplexObservationData h d × ObservationBlock h ↦
    1 + ∑ i, (Function.uncurry (@observationDataPoint h d) z i) ^ 2)
  fun_prop

theorem observationDataNumerator_continuous {h d : ℕ} :
    Continuous (Function.uncurry (@observationDataNumerator h d)) := by
  have hp := (dataPoint_contDiff (h := h) (d := d)).continuous
  unfold Function.uncurry observationDataNumerator
  fun_prop

theorem observationDataValue_contDiffAt {h d : ℕ} {a : ComplexObservationData h d} {z : ObservationBlock h}
    (hn : observationDataDenominator a z ≠ 0) :
    ContDiffAt ℂ 2 (Function.uncurry (@observationDataValue h d)) (a, z) := by
  have hp := dataPoint_contDiff (h := h) (d := d)
  have he : ContDiff ℂ 2 (Function.uncurry (@observationDataDenominator h d)) := by
    change ContDiff ℂ 2 (fun z : ComplexObservationData h d × ObservationBlock h ↦
      1 + ∑ i, (Function.uncurry (@observationDataPoint h d) z i) ^ 2)
    fun_prop
  have hc : ContDiff ℂ 2 (Function.uncurry (@observationDataNumerator h d)) := by
    unfold Function.uncurry observationDataNumerator
    fun_prop
  apply ContDiffAt.mul (by fun_prop)
  apply ContDiffAt.sub _ (by fun_prop)
  exact hc.contDiffAt.div (he.contDiffAt.pow d) (pow_ne_zero d hn)

private theorem dataDerivatives_continuousAt {h d : ℕ} {a : ComplexObservationData h d}
    (hn : observationDataDenominator a 0 ≠ 0) :
    ContinuousAt (fun b ↦ fderiv ℂ (observationDataValue b) 0) a ∧
    ContinuousAt (fun b ↦ fderiv ℂ (fderiv ℂ (observationDataValue b)) 0) a := by
  have hjet := observationDataValue_contDiffAt hn
  refine ⟨(hjet.fderiv (g := fun _ ↦ 0) (m := 1) contDiffAt_const (by norm_num)).continuousAt, ?_⟩
  let ψ := fun z : ComplexObservationData h d × ObservationBlock h ↦ fderiv ℂ (observationDataValue z.1) z.2
  have hψ : ContDiffAt ℂ 1 ψ (a, 0) := by
    have H := hjet.comp ((a, 0), (0 : ObservationBlock h))
      (show ContDiffAt ℂ 2 (fun z : (ComplexObservationData h d × ObservationBlock h) × ObservationBlock h ↦
        (z.1.1, z.2)) ((a, 0), 0) by fun_prop)
    exact ContDiffAt.fderiv (f := fun z : ComplexObservationData h d × ObservationBlock h ↦
      observationDataValue z.1) H contDiffAt_snd (by norm_num)
  exact (ContDiffAt.fderiv (f := fun z ↦ fderiv ℂ (observationDataValue z))
    (g := fun _ ↦ 0) (m := 0) hψ contDiffAt_const (by norm_num)).continuousAt

private def hardHessianRestriction (h : ℕ) :
    (ObservationBlock h →L[ℂ] ObservationBlock h →L[ℂ] ℂ) →ₗ[ℂ] ComplexHessian (1 + h) where
  toFun H := H.bilinearComp (ContinuousLinearMap.inr ℂ _ _) (ContinuousLinearMap.inr ℂ _ _)
  map_add' _ _ := by ext u v; rfl
  map_smul' _ _ := by ext u v; rfl

theorem observationDataJet_continuity {h d : ℕ} {a : ComplexObservationData h d}
    (hn : observationDataDenominator a 0 ≠ 0) :
    ContinuousAt (fun b ↦ fiberGradient (observationDataValue b) 0) a ∧
    ContinuousAt (fun b ↦ fiberHessian (observationDataValue b) 0) a ∧
    ∀ u : Fin 2 → ℂ, ContinuousAt (fun b ↦ hardGradientEval _ (1 + h)
      ((fderiv ℂ (fderiv ℂ (observationDataValue b)) 0) (u, 0))) a := by
  obtain ⟨h₁, h₂⟩ := dataDerivatives_continuousAt hn
  exact ⟨(hardGradientEval _ _).continuous.continuousAt.comp h₁,
    (hardHessianRestriction h).continuous_of_finiteDimensional.continuousAt.comp h₂,
    fun u ↦ (hardGradientEval _ _).continuous.continuousAt.comp (h₂.clm_apply continuousAt_const)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
