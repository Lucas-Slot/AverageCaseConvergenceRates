import Mathlib.MeasureTheory.Integral.Marginal
import OptimalConvergenceRates.AverageCase.UpperBounds.GaussianCoordinateSmallBall

/-!
# Gaussian coordinate-block marginal estimates

A finite block of independent standard Gaussian coordinates contributes its full box
small-ball factor even in the presence of an arbitrary nonnegative weight depending on
the complementary coordinates.
-/

open Finset Function MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Replace the coordinates in a selected finset by zero. -/
def zeroCoordinates {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) : ι → ℝ :=
  Function.updateFinset x s (fun _ ↦ 0)

theorem measurable_zeroCoordinates {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    Measurable (zeroCoordinates s : (ι → ℝ) → (ι → ℝ)) := by
  rw [measurable_pi_iff]
  intro i
  unfold zeroCoordinates Function.updateFinset
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, measurable_pi_apply]

theorem measurableSet_gaussianCoordinateBox (ι : Type*) [Fintype ι] (r : ℝ) :
    MeasurableSet (gaussianCoordinateBox ι r) := by
  rw [show gaussianCoordinateBox ι r =
      Set.univ.pi (fun _ : ι ↦ Icc (-r) r) by
    ext x
    simp only [gaussianCoordinateBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const, Set.mem_Icc, abs_le]]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The selected-coordinate box, expressed on the full product. -/
def coordinateBoxOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℝ) :
    Set (ι → ℝ) :=
  {x | s.restrict x ∈ gaussianCoordinateBox s r}

theorem measurableSet_coordinateBoxOn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ℝ) : MeasurableSet (coordinateBoxOn s r) := by
  rw [show coordinateBoxOn s r =
      ⋂ i : s, {x : ι → ℝ | |x i| ≤ r} by
    ext x
    simp [coordinateBoxOn, gaussianCoordinateBox]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply (i : ι)))
      measurable_const

/-- Marginal box estimate. If a nonnegative integrand is pointwise bounded on the
selected coordinate box by a weight depending only on the vector with those coordinates
zeroed, its full product integral is bounded by the Gaussian box probability times the
complementary-coordinate moment. -/
theorem gaussianProduct_lintegral_le_coordinateBox
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    {f g : (ι → ℝ) → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ x, f x ≤
      (coordinateBoxOn s r).indicator (fun x ↦ g (zeroCoordinates s x)) x) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) ≤
      ENNReal.ofReal ((2 * r) ^ s.card) *
        ∫⁻ x, g (zeroCoordinates s x)
          ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) := by
  let μ : ι → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  let B : ENNReal := ENNReal.ofReal ((2 * r) ^ s.card)
  let h : (ι → ℝ) → ENNReal := fun x ↦ B * g (zeroCoordinates s x)
  have hz : Measurable (zeroCoordinates s : (ι → ℝ) → (ι → ℝ)) :=
    measurable_zeroCoordinates s
  have hh : Measurable h := measurable_const.mul (hg.comp hz)
  have hbox : MeasurableSet (gaussianCoordinateBox s r) :=
    measurableSet_gaussianCoordinateBox s r
  have hmarg : (∫⋯∫⁻_s, f ∂μ) ≤ (∫⋯∫⁻_s, h ∂μ) := by
    intro x
    unfold lmarginal
    calc
      (∫⁻ y : s → ℝ, f (Function.updateFinset x s y)
          ∂Measure.pi fun _ : s ↦ ProbabilityTheory.gaussianReal 0 1) ≤
          ∫⁻ y : s → ℝ in gaussianCoordinateBox s r,
            g (zeroCoordinates s x)
            ∂Measure.pi fun _ : s ↦ ProbabilityTheory.gaussianReal 0 1 := by
        rw [← lintegral_indicator hbox]
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ gaussianCoordinateBox s r
        · rw [Set.indicator_of_mem hy]
          calc
            f (Function.updateFinset x s y) ≤
                g (zeroCoordinates s (Function.updateFinset x s y)) := by
              simpa [coordinateBoxOn, Function.restrict_updateFinset, hy] using
                hfg (Function.updateFinset x s y)
            _ = g (zeroCoordinates s x) := by
              congr 1
              exact Function.updateFinset_updateFinset_of_subset
                (s := s) (t := s) subset_rfl x y (fun _ ↦ 0)
        · have hzero : f (Function.updateFinset x s y) ≤ (0 : ENNReal) := by
            calc
              f (Function.updateFinset x s y) ≤
                  (coordinateBoxOn s r).indicator
                    (fun z ↦ g (zeroCoordinates s z))
                    (Function.updateFinset x s y) :=
                hfg (Function.updateFinset x s y)
              _ = 0 := by
                simp [coordinateBoxOn, Function.restrict_updateFinset, hy]
          simpa [Set.indicator, hy] using hzero
      _ = g (zeroCoordinates s x) *
          (Measure.pi fun _ : s ↦ ProbabilityTheory.gaussianReal 0 1)
            (gaussianCoordinateBox s r) := by
        rw [setLIntegral_const]
      _ ≤ g (zeroCoordinates s x) * B := by
        gcongr
        unfold B
        simpa [Fintype.card_coe] using gaussianProduct_coordinateBox_le s hr
      _ = B * g (zeroCoordinates s x) := mul_comm _ _
      _ = ∫⁻ y : s → ℝ, h (Function.updateFinset x s y)
          ∂Measure.pi fun _ : s ↦ ProbabilityTheory.gaussianReal 0 1 := by
        unfold h
        simp_rw [zeroCoordinates,
          Function.updateFinset_updateFinset_of_subset
            (s := s) (t := s) subset_rfl x]
        simp
  have hmain := lintegral_le_of_lmarginal_le (μ := μ) s hf hh hmarg
  dsimp [h] at hmain
  have hfactor :
      (∫⁻ x : ι → ℝ, B * g (zeroCoordinates s x) ∂Measure.pi μ) =
        B * ∫⁻ x : ι → ℝ, g (zeroCoordinates s x) ∂Measure.pi μ :=
    lintegral_const_mul B (hg.comp hz)
  rw [hfactor] at hmain
  simpa [B, μ] using hmain

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
