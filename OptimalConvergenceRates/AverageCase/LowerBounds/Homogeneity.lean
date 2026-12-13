import OptimalConvergenceRates.AverageCase.LowerBounds.KostlanExpectation

/-! Positive homogeneity of the real sphere SOS error for the quartic lower-bound model. -/

open MvPolynomial Finset MeasureTheory Set

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open QuarticConvergence SphereBallTransfers

/-- Above the repair order, the real hierarchy error is positively homogeneous in quartic
coefficients. -/
theorem sphereSOSError_smul {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G : QuarticForm5) {c : ℝ} (hc : 0 < c) :
    sphereSOSError (c • G).toMvPolynomial s =
      c * sphereSOSError G.toMvPolynomial s := by
  have hpne := sphereSOSFeasible_nonempty_of_repair hrepair hs G
  have hcpne := sphereSOSFeasible_nonempty_of_repair hrepair hs (c • G)
  rw [sphereSOSError, sphereSOSError, QuarticForm5.toMvPolynomial_smul,
    spherePolyMin_const_mul (by omega) G.toMvPolynomial hc.le,
    sSup_sphereSOSFeasible_const_mul G.toMvPolynomial hc hpne]
  · ring
  · simpa [QuarticForm5.toMvPolynomial_smul] using hcpne
  · exact sphereSet_nonempty (by omega)

end AverageCase
end OptimalConvergenceRates

end
