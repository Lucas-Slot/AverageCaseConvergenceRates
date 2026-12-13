import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawObservedValue

/-! # The Borel section value as a function of the original form and displacement -/

noncomputable section

open Set Metric MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem continuous_coordinate_hessian (h d : ℕ) :
    let e := jetCoordinatesEquiv (n := 3 + h) (le_rfl : 2 * d ≤ 2 * d)
    Continuous (fun z ↦ fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (e z).val)) 0) := by
  intro e
  let f (z : PoleJetIndex (3 + h) (2 * d) (2 * d) → ℝ) := packedFlagJet (h := h) (e z).val
  have hf : ContDiff ℝ ⊤ (Function.uncurry f) := by
    change ContDiff ℝ ⊤ (fun x : (PoleJetIndex (3 + h) (2 * d) (2 * d) → ℝ) ×
      RealFlagBlock h ↦ MvPolynomial.eval (flagRealPacking h x.2) (jetPolynomial x.1))
    unfold jetPolynomial
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    have hp : ContDiff ℝ ⊤ (flagRealPacking h) :=
      (flagRealPacking h).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    apply ContDiff.sum
    intro i _
    apply ContDiff.mul (by fun_prop)
    apply contDiff_prod
    intro j _
    exact ((contDiff_apply ℝ (fun _ : Fin (3 + h) ↦ ℝ) j).comp (hp.comp contDiff_snd)).pow _
  have row {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (g : X → E → Y) (hg : ContDiff ℝ ⊤ (Function.uncurry g)) :
      ContDiff ℝ ⊤ (Function.uncurry fun x ↦ fderiv ℝ (g x)) := by
    apply ContDiff.fderiv (g := Prod.snd) (m := ⊤) _ contDiff_snd (by simp)
    exact hg.comp (contDiff_fst.fst.prodMk contDiff_snd)
  let A := PoleJetIndex (3 + h) (2 * d) (2 * d) → ℝ
  have hz : Continuous (fun z : A ↦ (z, (0 : RealFlagBlock h))) := continuous_id.prodMk continuous_const
  have hc := (row _ (row f hf)).continuous.comp hz
  exact hc

theorem continuous_fullJet_hessian {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) :
    Continuous (fun F : Form ((3 + h) + 1) (2 * d) ↦
      fderiv ℝ (fderiv ℝ (packedFlagJet (h := h) (fullProjectiveJet p U F).val)) 0) := by
  let e := jetCoordinatesEquiv (n := 3 + h) (le_rfl : 2 * d ≤ 2 * d)
  let Z := (fullProjectiveJet (d := d) p U).trans e.symm
  have hc := (continuous_coordinate_hessian h d).comp Z.toLinearMap.continuous_of_finiteDimensional
  have he (F : Form ((3 + h) + 1) (2 * d)) :
      (fullProjectiveJet p U F).val = (e (Z F)).val := congrArg Subtype.val (e.apply_symm_apply _).symm
  simp_rw [he]
  exact hc

/-- At fixed physical cutoffs, the measured section is jointly measurable in the
original sampled form and the target of its real soft tilt equation. -/
theorem measurable_fullJet_observedValue {h d : ℕ} (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h))
    (sc hc : ℝ) : Measurable fun z : Form ((3 + h) + 1) (2 * d) × (Fin 2 → ℝ) ↦
      rawObservedValue p U z.1 (fderiv ℝ (fderiv ℝ (packedFlagJet (h := h)
        (fullProjectiveJet p U z.1).val)) 0) z.2 sc hc :=
  measurable_rawObservedValue p U continuous_fst ((continuous_fullJet_hessian p U).comp
    continuous_fst) continuous_snd continuous_const continuous_const

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
