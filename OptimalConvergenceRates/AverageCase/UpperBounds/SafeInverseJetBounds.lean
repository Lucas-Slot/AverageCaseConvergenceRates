import OptimalConvergenceRates.AverageCase.UpperBounds.SafeStereographicInverse
import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledJetComposition

/-! Uniform finite-order ambient jets of the two safe inverse charts on the sphere. -/

open Finset Set
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open QuarticConvergence SphereBallTransfers

private def safeInverseSign (b : Bool) : ℝ := if b then 1 else -1

theorem exists_safeStereographicInverse_sphere_deriv_bound (d q : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {sign : ℝ}, sign ^ 2 = 1 →
      ∀ j, j ≤ q → ∀ x, x ∈ sphereSet (d + 1) →
        ‖iteratedFDeriv ℝ j (safeStereographicInverse (d := d) sign) x‖ ≤ K := by
  let J := Bool × {j : ℕ // j ≤ q}
  letI : Fintype J := Fintype.ofFinite J
  have hbound : ∀ a : J, ∃ M : ℝ, ∀ x ∈ sphereSet (d + 1),
      ‖iteratedFDeriv ℝ a.2.1
        (safeStereographicInverse (d := d) (safeInverseSign a.1)) x‖ ≤ M := by
    intro a
    have hcontinuous : ContinuousOn
        (iteratedFDeriv ℝ a.2.1
          (safeStereographicInverse (d := d) (safeInverseSign a.1)))
        (sphereSet (d + 1)) :=
      ((safeStereographicInverse_contDiff (d := d) (safeInverseSign a.1) q).continuous_iteratedFDeriv (by exact_mod_cast a.2.2)).continuousOn
    exact sphereSet_compact.exists_bound_of_continuousOn hcontinuous
  choose M hM using hbound
  let K := max (∑ a : J, max (M a) 0) 1
  refine ⟨K, le_max_right _ _, ?_⟩
  intro sign hsign j hj x hx
  rcases sq_eq_one_iff.mp hsign with hplus | hminus
  · subst sign
    let a : J := (true, ⟨j, hj⟩)
    have hMa : M a ≤ ∑ b : J, max (M b) 0 :=
      (le_max_left (M a) 0).trans <|
        Finset.single_le_sum (fun b _ ↦ le_max_right (M b) 0) (Finset.mem_univ a)
    have haBound : ‖iteratedFDeriv ℝ j
        (safeStereographicInverse (d := d) 1) x‖ ≤ M a := by
      simpa [a, safeInverseSign] using hM a x hx
    exact haBound.trans (hMa.trans (le_max_left _ _))
  · subst sign
    let a : J := (false, ⟨j, hj⟩)
    have hMa : M a ≤ ∑ b : J, max (M b) 0 :=
      (le_max_left (M a) 0).trans <|
        Finset.single_le_sum (fun b _ ↦ le_max_right (M b) 0) (Finset.mem_univ a)
    have haBound : ‖iteratedFDeriv ℝ j
        (safeStereographicInverse (d := d) (-1)) x‖ ≤ M a := by
      simpa [a, safeInverseSign] using hM a x hx
    exact haBound.trans (hMa.trans (le_max_left _ _))

theorem shiftedSafeStereographicInverse_deriv_le
    {d q : ℕ} {K sign : ℝ} (hK : ∀ j, j ≤ q → ∀ x,
      x ∈ sphereSet (d + 1) →
        ‖iteratedFDeriv ℝ j (safeStereographicInverse (d := d) sign) x‖ ≤ K)
    (u : Fin d → ℝ) {j : ℕ} (hjpos : 1 ≤ j) (hjq : j ≤ q)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ sphereSet (d + 1)) :
    ‖iteratedFDeriv ℝ j
      (fun y ↦ safeStereographicInverse sign y - u) x‖ ≤ K := by
  have hsafe : ContDiffAt ℝ j (safeStereographicInverse (d := d) sign) x :=
    (safeStereographicInverse_contDiff sign j).contDiffAt
  have hconst : ContDiffAt ℝ j (fun _ : Fin (d + 1) → ℝ ↦ u) x := contDiffAt_const
  change ‖iteratedFDeriv ℝ j
    (safeStereographicInverse (d := d) sign - fun _ ↦ u) x‖ ≤ K
  rw [iteratedFDeriv_sub_apply hsafe hconst,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
  simp only [Pi.zero_apply, sub_zero]
  exact hK j hjq x hx

end OptimalConvergenceRates.AverageCase.UpperBounds
