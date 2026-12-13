import OptimalConvergenceRates.AverageCase.OptimalBoundsCommon

/-! The manuscript's full-degree error and its Gaussian means. -/

noncomputable section

open MeasureTheory MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalBounds
open Kostlan QuarticConvergence SphereBallTransfers

def fullDegreeGap {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) : ℝ :=
  spherePolyMin p - sSup {l : ℝ | FullDegreeCertificate (p - C l) k}

theorem fullDegreeGap_eq {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ k) :
    fullDegreeGap p k = sphereSOSError p (k / 2) := by
  rw [fullDegreeGap, fullDegreeFeasible_eq p hp, sphereSOSError]

def rawFullDegreeMeanGap (n D k : ℕ) : ℝ :=
  ∫ G : Form n D, fullDegreeGap G.toMvPolynomial k ∂law n D

def normalizedFullDegreeMeanGap (n D k : ℕ) : ℝ :=
  ∫ G : Form n D, fullDegreeGap G.bwNormalize.toMvPolynomial k ∂law n D

theorem rawFullDegreeMeanGap_eq {n D k : ℕ} (hk : D ≤ k) :
    rawFullDegreeMeanGap n D k = rawMeanGap n D (k / 2) := by
  exact integral_congr_ae (ae_of_all _ fun G ↦ fullDegreeGap_eq _ (G.toMvPolynomial_totalDegree_le.trans hk))

theorem normalizedFullDegreeMeanGap_eq {n D k : ℕ} (hk : D ≤ k) :
    normalizedFullDegreeMeanGap n D k = normalizedMeanGap n D (k / 2) := by
  exact integral_congr_ae (ae_of_all _ fun G ↦
    fullDegreeGap_eq _ (G.bwNormalize.toMvPolynomial_totalDegree_le.trans hk))

end OptimalConvergenceRates.AverageCase.OptimalBounds
