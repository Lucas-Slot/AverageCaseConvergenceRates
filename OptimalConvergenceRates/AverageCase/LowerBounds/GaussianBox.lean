import OptimalConvergenceRates.AverageCase.LowerBounds.ChoiLamSeed
import Mathlib.MeasureTheory.Integral.Pi

/-! Quantitative small-box probabilities for the Kostlan coefficient vector. -/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open ProbabilityTheory

/-- A closed coordinate box of radius `r` around `m`. -/
def coeffBox (m : QuarticForm5) (r : ℝ) : Set QuarticForm5 :=
  Set.univ.pi fun a ↦ Set.Icc (m a - r) (m a + r)

theorem measurableSet_coeffBox (m : QuarticForm5) (r : ℝ) :
    MeasurableSet (coeffBox m r) := by
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem mem_coeffBox_iff (G m : QuarticForm5) (r : ℝ) :
    G ∈ coeffBox m r ↔ ∀ a, |G a - m a| ≤ r := by
  simp only [coeffBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  constructor
  · intro h a
    constructor <;> linarith [h a |>.1, h a |>.2]
  · intro h a
    have ha := h a
    constructor <;> linarith [ha.1, ha.2]

/-- A fixed positive lower bound for the density on every interval of radius at most one
centered at `m`. -/
def gaussianUnitDensityLower (m : ℝ) (v : NNReal) : ℝ :=
  gaussianPDFReal 0 v (|m| + 1)

theorem gaussianUnitDensityLower_pos (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    0 < gaussianUnitDensityLower m v :=
  gaussianPDFReal_pos 0 v (|m| + 1) hv

theorem gaussianUnitDensityLower_le_pdf {m x r : ℝ} {v : NNReal}
    (hv : v ≠ 0) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : x ∈ Set.Icc (m - r) (m + r)) :
    gaussianUnitDensityLower m v ≤ gaussianPDFReal 0 v x := by
  have hxm : |x - m| ≤ r := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hxabs : |x| ≤ |m| + 1 := by
    calc
      |x| = |(x - m) + m| := by ring_nf
      _ ≤ |x - m| + |m| := abs_add_le _ _
      _ ≤ |m| + 1 := by linarith
  have hxnonneg : 0 ≤ |x| := abs_nonneg x
  have hmnonneg : 0 ≤ |m| + 1 := by positivity
  have hsq : x ^ 2 ≤ (|m| + 1) ^ 2 := by
    rw [← sq_abs x]
    nlinarith
  have hvreal : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  simp only [gaussianUnitDensityLower, gaussianPDFReal, sub_zero]
  apply mul_le_mul_of_nonneg_left
  · apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_right hsq
      (show 0 ≤ 2 * (v : ℝ) by positivity)
    simpa only [neg_div] using neg_le_neg hdiv
  · positivity

/-- A centered Gaussian assigns at least `2 r` times a fixed positive density to the
radius-`r` interval, uniformly for `0 ≤ r ≤ 1`. -/
theorem gaussianReal_real_Icc_lower (m r : ℝ) {v : NNReal}
    (hv : v ≠ 0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    2 * r * gaussianUnitDensityLower m v ≤
      (gaussianReal 0 v).real (Set.Icc (m - r) (m + r)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv]
  have hintNonneg : 0 ≤ ∫ x in Set.Icc (m - r) (m + r), gaussianPDFReal 0 v x :=
    integral_nonneg_of_ae <| ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 v x
  rw [ENNReal.toReal_ofReal hintNonneg]
  have hvolume : volume.real (Set.Icc (m - r) (m + r)) = 2 * r := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal]
    · ring
    · linarith
  calc
    2 * r * gaussianUnitDensityLower m v =
        volume.real (Set.Icc (m - r) (m + r)) * gaussianUnitDensityLower m v := by
      rw [hvolume]
    _ ≤ ∫ x in Set.Icc (m - r) (m + r), gaussianPDFReal 0 v x := by
      simpa [smul_eq_mul] using setIntegral_ge_of_const_le
        (μ := volume) (s := Set.Icc (m - r) (m + r))
        (f := gaussianPDFReal 0 v) (c := gaussianUnitDensityLower m v)
        measurableSet_Icc (by simp [Real.volume_Icc])
        (fun x hx ↦ gaussianUnitDensityLower_le_pdf hv hr0 hr1 hx)
        (integrable_gaussianPDFReal 0 v).integrableOn

theorem kostlanQuarticVariance_ne_zero (a : QuarticMonomialIndex) :
    kostlanQuarticVariance a ≠ 0 := by
  exact Kostlan.variance_ne_zero a

/-- The Kostlan product measure of a coefficient box is the product of its one-dimensional
Gaussian interval probabilities. -/
theorem kostlanQuarticLaw_real_coeffBox (m : QuarticForm5) (r : ℝ) :
    kostlanQuarticLaw.real (coeffBox m r) =
      ∏ a, (gaussianReal 0 (kostlanQuarticVariance a)).real
        (Set.Icc (m a - r) (m a + r)) := by
  rw [measureReal_def, coeffBox]
  change ((Measure.pi fun a : QuarticMonomialIndex ↦ gaussianReal 0 (kostlanQuarticVariance a))
    (Set.univ.pi fun a ↦ Set.Icc (m a - r) (m a + r))).toReal = _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp only [measureReal_def]

/-- Quantitative small-box probability for the concrete Kostlan quartic law. -/
theorem kostlanQuarticLaw_real_coeffBox_lower (m : QuarticForm5) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * r) ^ Fintype.card QuarticMonomialIndex *
        (∏ a, gaussianUnitDensityLower (m a) (kostlanQuarticVariance a)) ≤
      kostlanQuarticLaw.real (coeffBox m r) := by
  rw [kostlanQuarticLaw_real_coeffBox]
  calc
    (2 * r) ^ Fintype.card QuarticMonomialIndex *
        (∏ a, gaussianUnitDensityLower (m a) (kostlanQuarticVariance a)) =
        (∏ _a : QuarticMonomialIndex, 2 * r) *
          (∏ a, gaussianUnitDensityLower (m a) (kostlanQuarticVariance a)) := by
            rw [Finset.prod_const]
            rfl
    _ = ∏ a, ((2 * r) * gaussianUnitDensityLower (m a)
          (kostlanQuarticVariance a)) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ a, (gaussianReal 0 (kostlanQuarticVariance a)).real
          (Set.Icc (m a - r) (m a + r)) := by
      apply Finset.prod_le_prod₀
      · intro a _
        exact mul_nonneg (mul_nonneg (by norm_num) hr0)
          (gaussianUnitDensityLower_pos (m a) (kostlanQuarticVariance_ne_zero a)).le
      · intro a _
        exact gaussianReal_real_Icc_lower (m a) r
          (kostlanQuarticVariance_ne_zero a) hr0 hr1

/-- There are exactly 70 ordinary monomials of degree four in five variables. -/
theorem card_quarticMonomialIndex : Fintype.card QuarticMonomialIndex = 70 := by
  set_option maxRecDepth 100000 in
    decide

end AverageCase
end OptimalConvergenceRates

end
