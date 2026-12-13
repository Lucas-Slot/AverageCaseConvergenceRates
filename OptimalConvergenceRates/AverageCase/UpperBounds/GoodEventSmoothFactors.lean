import OptimalConvergenceRates.AverageCase.UpperBounds.LocalFactorSmoothness

/-!
# Smoothness of the exact good-event factor family

Every coordinate in the finite patch factorization has a globally smooth ambient extension.
This includes the exterior coordinate: its square root is the globally smooth safe square root,
not the raw square root of the centered objective.
-/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem centeredFormEvaluation_contDiff {n D q : ℕ} (G : Form n D) :
    ContDiff ℝ q (centeredFormEvaluation G) := by
  unfold centeredFormEvaluation
  exact QuarticConvergence.mvPolynomial_eval_contDiff
    (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) q

theorem sphereLocalMinimumCutoff_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) (a t : ℝ) (p : SphereLocalMinimum G) :
    ContDiff ℝ q (sphereLocalMinimumCutoff G a t p) := by
  unfold sphereLocalMinimumCutoff
  exact scaledPatchCutoff_contDiff (Fin (d + 1) → ℝ) a t p.1 q

theorem spherePatchWeight_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) (a t : ℝ) (p : SphereLocalMinimum G) :
    ContDiff ℝ q (spherePatchWeight G a t p) := by
  unfold spherePatchWeight
  exact trigPatchWeight_contDiff q (sphereLocalMinimumCutoff G a t)
    (fun r ↦ sphereLocalMinimumCutoff_contDiff G a t r) p

theorem sphereExteriorWeight_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) (a t : ℝ)
    [Fintype (SphereLocalMinimum G)] :
    ContDiff ℝ q (sphereExteriorWeight G a t) := by
  unfold sphereExteriorWeight
  exact trigExteriorWeight_contDiff q (sphereLocalMinimumCutoff G a t)
    (fun p ↦ sphereLocalMinimumCutoff_contDiff G a t p)

theorem sphereExteriorFactor_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ}
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)] :
    ContDiff ℝ q (sphereExteriorFactor G a beta0 t) := by
  unfold sphereExteriorFactor
  exact (sphereExteriorWeight_contDiff G a t).mul
    ((safeSqrt_contDiff (by positivity) q).comp
      (centeredFormEvaluation_contDiff G))

theorem goodEvent_finitePatchFactor_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ}
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (j : FinitePatchFactorIndex (SphereLocalMinimum G) d) :
    ContDiff ℝ q
      (finitePatchFactor (sphereExteriorFactor G a beta0 t)
        (spherePatchWeight G a t)
        (fun p ↦ centeredPolynomialRoot G.toMvPolynomial p.1)
        (sphereLocalQuadraticFactor G) j) := by
  cases j with
  | none => exact sphereExteriorFactor_contDiff G hbeta0 ht
  | some pr =>
      rcases pr with ⟨p, r⟩
      cases r with
      | none =>
          exact (spherePatchWeight_contDiff G a t p).mul contDiff_const
      | some r =>
          exact (spherePatchWeight_contDiff G a t p).mul
            (sphereLocalQuadraticFactor_contDiff G p r)

end OptimalConvergenceRates.AverageCase.UpperBounds
