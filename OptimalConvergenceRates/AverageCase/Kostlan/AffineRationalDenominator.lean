import OptimalConvergenceRates.AverageCase.Kostlan.MovingRationalJets

/-! The projective denominator in affine coordinates, including singular matrices. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

def affineRationalDenominator {n : ℕ} (d : ℕ) (u : AffineParameters n) : MvPolynomial (Fin n) ℝ :=
  aeval (R := ℝ) (matrixAffineCoordinates u)
    ((1 + ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ d)

theorem affineRationalDenominator_frame {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (U : ChartFrame n) :
    affineRationalDenominator d (frameParameters p U).1 = rationalDenominator d p U := rfl

end OptimalConvergenceRates.AverageCase.Kostlan
