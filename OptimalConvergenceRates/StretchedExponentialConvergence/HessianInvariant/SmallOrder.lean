import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyConvergence

/-!
# A fixed-degree certificate from the centered Fourier budget

The residual repair applies to the entire centered polynomial, independently of
any conditioning or smooth factorization. It supplies feasibility at every degree
above `fixedStartingDegree`, including the small-order regime of the uniform rate.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open MvPolynomial

/-- A starting certificate degree independent of the Hessian lower bound. -/
def fixedStartingDegree (n D : ℕ) : ℕ := 2 * n * max 1 D

/-- Repairing the entire centered Fourier polynomial gives a fixed-order certificate. -/
theorem centeredBudget_certificate {n D R : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {U : ℝ} (hD : p.totalDegree ≤ D) (hU : centeredCubeFourierNorm p ≤ U)
    (hR : fixedStartingDegree n D ≤ R) :
    p - C (polyMin p - U) ∈ BoxPreordering n R := by
  let q := p - C (polyMin p)
  have hqD : q.totalDegree ≤ 2 * max 1 D := by
    have h := (totalDegree_sub_C_le p (polyMin p)).trans hD
    dsimp [q]
    omega
  have hcert := finiteFourier_residualRepair_to_boxPreordering
    (cosineFourierPolynomial q) (max 1 D)
    (fun ω hω ↦ (mem_frequencyBox (2 * max 1 D) ω).1
      (support_cosineFourierPolynomial_subset q _ hqD hω)) q
    (fun y ↦ eval_cosineFourierPolynomial q y)
  have hbudget : (cosineFourierPolynomial q).l1Norm ≤ U := by
    simpa only [centeredCubeFourierNorm, cubeFourierNorm_eq_l1Norm] using hU
  have h := box_preordering_mono hR (boxPreordering_add_constant_mono hcert hbudget)
  convert h using 1
  simp only [q, map_sub]
  ring

/-- The fixed-order certificate makes the hierarchy real and bounds its gap by the budget. -/
theorem centeredBudget_hierarchy {n D R : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {U : ℝ} (hD : p.totalDegree ≤ D) (hU : centeredCubeFourierNorm p ≤ U)
    (hR : fixedStartingDegree n D ≤ R) :
    ∃ b : ℝ, lasserre_bound_box_preo p R = (b : WithBot ℝ) ∧
      0 ≤ polyMin p - b ∧ polyMin p - b ≤ U :=
  hierarchy_gap_of_certificate p (centeredBudget_certificate p hD hU hR)

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
