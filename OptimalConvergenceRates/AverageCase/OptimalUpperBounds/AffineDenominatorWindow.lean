import OptimalConvergenceRates.AverageCase.Kostlan.AffineRationalDenominator
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifthPolynomial
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Measurability of the coefficients of the projective denominator along moving parabolas. -/

noncomputable section

open MeasureTheory Polynomial Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {Ω : Type*} [MeasurableSpace Ω]

private def MeasurableCoefficients (f : Ω → ℂ[X]) := ∀ k, Measurable fun z ↦ (f z).coeff k

private theorem MeasurableCoefficients.add {f g : Ω → ℂ[X]} (hf : MeasurableCoefficients f)
    (hg : MeasurableCoefficients g) : MeasurableCoefficients (fun z ↦ f z + g z) := by
  intro k
  simpa only [coeff_add, Pi.add_def] using (hf k).add (hg k)

private theorem MeasurableCoefficients.mul {f g : Ω → ℂ[X]} (hf : MeasurableCoefficients f)
    (hg : MeasurableCoefficients g) : MeasurableCoefficients (fun z ↦ f z * g z) := by
  intro k
  simp only [coeff_mul]
  exact Finset.measurable_fun_sum _ fun p _ ↦ (hf p.1).mul (hg p.2)

private theorem MeasurableCoefficients.pow {f : Ω → ℂ[X]} (hf : MeasurableCoefficients f)
    (k : ℕ) : MeasurableCoefficients (fun z ↦ f z ^ k) := by
  induction k with
  | zero => intro i; simpa only [pow_zero] using (measurable_const (a := (1 : ℂ[X]).coeff i))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem MeasurableCoefficients.sum {ι : Type*} (I : Finset ι) (f : ι → Ω → ℂ[X])
    (hf : ∀ i ∈ I, MeasurableCoefficients (f i)) :
    MeasurableCoefficients (fun z ↦ ∑ i ∈ I, f i z) := by
  intro k
  simp only [finsetSum_coeff]
  exact Finset.measurable_fun_sum _ fun i hi ↦ hf i hi k

attribute [local irreducible] projectiveParabolaPolynomial

set_option maxHeartbeats 800000 in
-- Coefficient measurability composes the affine and parabolic polynomial substitutions.
theorem measurable_affineDenominator_parabola_coeff {n : ℕ} (d k : ℕ)
    {A : Ω → AffineParameters n} (hA : Measurable A) {v w : Ω → Fin n → ℂ}
    (hv : Measurable v) (hw : Measurable w) :
    Measurable fun z ↦ (projectiveParabolaPolynomial (v z) (w z)
      (affineRationalDenominator d (A z))).coeff k := by
  let L z := projectiveParabolaPolynomial (v z) (w z)
  have hc {a : Ω → ℝ} (ha : Measurable a) :
      MeasurableCoefficients (fun z ↦ L z (MvPolynomial.C (a z))) := by
    intro i
    simp only [L, projectiveParabolaPolynomial, MvPolynomial.eval₂Hom_C, RingHom.coe_comp,
      Function.comp_apply, Polynomial.coeff_C]
    split_ifs
    · exact continuous_ofReal.measurable.comp ha
    · exact measurable_const
  have hx (j : Fin n) : MeasurableCoefficients (fun z ↦ L z (MvPolynomial.X j)) := by
    intro i
    exact (projective_parabola_coeff_continuous (n := n) Prod.fst Prod.snd
      continuous_fst continuous_snd (MvPolynomial.X j) i).measurable.comp (hv.prodMk hw)
  have hcoord (i : Fin n) : MeasurableCoefficients (fun z ↦ L z (matrixAffineCoordinates (A z) i)) := by
    simp only [matrixAffineCoordinates, map_add, map_sum, map_mul]
    apply MeasurableCoefficients.add (hc ((measurable_pi_apply i).comp (measurable_fst.comp hA)))
    apply MeasurableCoefficients.sum
    intro j _
    apply MeasurableCoefficients.mul _ (hx j)
    exact hc ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp hA)))
  apply (show MeasurableCoefficients (fun z ↦ L z (affineRationalDenominator d (A z))) from ?_) k
  simp only [affineRationalDenominator, map_pow, map_add, map_one, map_sum, MvPolynomial.aeval_X]
  apply MeasurableCoefficients.pow
  apply MeasurableCoefficients.add (fun _ ↦ measurable_const)
  apply MeasurableCoefficients.sum
  exact fun i _ ↦ (hcoord i).pow 2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
