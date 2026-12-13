/-
  OptimalConvergenceRates/AverageCase/Kostlan/QuarticFive.lean

  Compatibility names for the five-variable quartic model used by the lower bounds.
-/
import OptimalConvergenceRates.AverageCase.Kostlan.BombieriWeyl

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

/-- Multi-indices of ordinary quartic monomials in five variables. -/
abbrev QuarticMonomialIndex := Kostlan.MonomialIndex 5 4

/-- Five-variable quartics in ordinary monomial coordinates. -/
abbrev QuarticForm5 := Kostlan.Form 5 4

/-- Compatibility name for the ordinary monomial associated with a quartic multi-index. -/
abbrev quarticMonomial (a : QuarticMonomialIndex) : MvPolynomial (Fin 5) ℝ :=
  Kostlan.monomial a

namespace QuarticForm5

abbrev toMvPolynomial (G : QuarticForm5) : MvPolynomial (Fin 5) ℝ :=
  Kostlan.Form.toMvPolynomial G

abbrev coeffL1 (G : QuarticForm5) : ℝ := Kostlan.Form.coeffL1 G

abbrev coeffDist (G H : QuarticForm5) : ℝ := Kostlan.Form.coeffDist G H

@[simp]
theorem coeffL1_nonneg (G : QuarticForm5) : 0 ≤ G.coeffL1 :=
  Kostlan.Form.coeffL1_nonneg G

@[simp]
theorem coeffDist_nonneg (G H : QuarticForm5) : 0 ≤ G.coeffDist H :=
  Kostlan.Form.coeffDist_nonneg G H

theorem toMvPolynomial_totalDegree_le (G : QuarticForm5) :
    G.toMvPolynomial.totalDegree ≤ 4 :=
  Kostlan.Form.toMvPolynomial_totalDegree_le G

theorem abs_eval_toMvPolynomial_le_coeffL1 (G : QuarticForm5)
    (x : Fin 5 → ℝ) (hx : x ∈ SphereBallTransfers.sphereSet 5) :
    |MvPolynomial.eval x G.toMvPolynomial| ≤ G.coeffL1 :=
  Kostlan.Form.abs_eval_toMvPolynomial_le_coeffL1 G x hx

@[simp]
theorem toMvPolynomial_zero :
    toMvPolynomial (0 : QuarticForm5) = 0 :=
  Kostlan.Form.toMvPolynomial_zero

theorem toMvPolynomial_sub (G H : QuarticForm5) :
    (G - H).toMvPolynomial = G.toMvPolynomial - H.toMvPolynomial :=
  Kostlan.Form.toMvPolynomial_sub G H

theorem toMvPolynomial_smul (c : ℝ) (G : QuarticForm5) :
    (c • G).toMvPolynomial = C c * G.toMvPolynomial :=
  Kostlan.Form.toMvPolynomial_smul c G

theorem abs_eval_sub_le_coeffDist (G H : QuarticForm5) (x : Fin 5 → ℝ)
    (hx : x ∈ SphereBallTransfers.sphereSet 5) :
    |MvPolynomial.eval x G.toMvPolynomial - MvPolynomial.eval x H.toMvPolynomial| ≤
      G.coeffDist H :=
  Kostlan.Form.abs_eval_sub_le_coeffDist G H x hx

abbrev bwNorm (G : QuarticForm5) : ℝ := Kostlan.Form.bwNorm G

abbrev bwNormalize (G : QuarticForm5) : QuarticForm5 := Kostlan.Form.bwNormalize G

@[simp]
theorem bwNormalize_zero :
    bwNormalize (0 : QuarticForm5) = 0 :=
  Kostlan.Form.bwNormalize_zero

end QuarticForm5

theorem quarticMonomial_totalDegree_le (a : QuarticMonomialIndex) :
    (quarticMonomial a).totalDegree ≤ 4 :=
  Kostlan.monomial_totalDegree_le a

theorem abs_eval_quarticMonomial_le_one (a : QuarticMonomialIndex) (x : Fin 5 → ℝ)
    (hx : x ∈ SphereBallTransfers.sphereSet 5) :
    |MvPolynomial.eval x (quarticMonomial a)| ≤ 1 :=
  Kostlan.abs_eval_monomial_le_one a x hx

/-- Compatibility specialization of the generic Kostlan coefficient variance. -/
abbrev kostlanQuarticVariance (a : QuarticMonomialIndex) : NNReal :=
  Kostlan.variance a

/-- Compatibility specialization of the generic Kostlan law. -/
abbrev kostlanQuarticLaw : MeasureTheory.Measure QuarticForm5 :=
  Kostlan.law 5 4

/-- Compatibility specialization of the normalized generic Kostlan law. -/
abbrev normalizedKostlanQuarticLaw : MeasureTheory.Measure QuarticForm5 :=
  Kostlan.normalizedLaw 5 4

end AverageCase
end OptimalConvergenceRates

end
