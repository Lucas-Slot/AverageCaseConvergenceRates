import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.MinimaGeometry

/-!
# Derived conditioning around all local minima

This is the geometric bridge from the public pointwise Hessian hypothesis to the
finite collection used in the smooth sum-of-squares construction. Its gap and radius
are the explicit formulas in `Invariant.lean`.
-/

noncomputable section

open MvPolynomial Metric Set

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ}

/-- The Hessian condition alone produces every geometric input to the factorization. -/
theorem CubeLiftLocalMinHessian.exists_conditionedLocalMinima
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U) :
    ∃ Z : Finset (UnitAddTorus (Fin n)),
      ConditionedLocalMinima p Z (hessianRadius n D U t) (hessianGap n D U t) (t / 2) := by
  obtain ⟨Z, hne, hZ, hd⟩ := h.exists_finset_localMin ht hU hD hbudget
  refine ⟨Z, hne, hZ, hd, ?_, h.exterior_gap ht hU hD hbudget Z hZ⟩
  intro z hz y hy
  apply h.hessian_on_ball ht hU hD hbudget ((hZ z).mpr hz) y
  have hα := hessianRadius_pos n D hU ht
  change dist (fun i ↦ (y i : UnitAddCircle)) z < _ at hy ⊢
  linarith

/-- Every listed center is stationary at every real representative. -/
theorem ConditionedLocalMinima.stationary
    {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))} {α β lam : ℝ}
    (hZ : ConditionedLocalMinima p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (y : Fin n → ℝ)
    (hy : (fun i ↦ (y i : UnitAddCircle)) = z) :
    fderiv ℝ (periodicCosineLift p) y = 0 :=
  periodicCosineLift_fderiv_eq_zero_of_localMin p ((hZ.localMinimum_iff z).mpr hz) y hy

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
