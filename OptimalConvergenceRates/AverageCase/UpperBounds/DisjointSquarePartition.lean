import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledBumpCutoff
import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledScalarFunctions

/-!
# A finite square partition from disjoint smooth cutoffs

Pairwise-disjoint scalar cutoffs are converted into square weights by the sine/cosine
construction.  At each point at most one cutoff is nonzero, so the partition identity is the
ordinary identity `cos² + sin² = 1`, with no denominator and no dependence on the number of
patches.
-/

open Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- The local square weight attached to a scalar cutoff. -/
def trigPatchWeight {X ι : Type*} (cutoff : ι → X → ℝ) (p : ι) (x : X) : ℝ :=
  Real.sin ((Real.pi / 2) * cutoff p x)

/-- The exterior square weight.  Disjointness makes this equal to the cosine of the unique
active cutoff angle, or to one if no cutoff is active. -/
def trigExteriorWeight {X ι : Type*} [Fintype ι]
    (cutoff : ι → X → ℝ) (x : X) : ℝ :=
  1 + ∑ p : ι, (Real.cos ((Real.pi / 2) * cutoff p x) - 1)

@[simp] theorem trigPatchWeight_eq_zero_of_cutoff_eq_zero {X ι : Type*}
    (cutoff : ι → X → ℝ) (p : ι) (x : X) (h : cutoff p x = 0) :
    trigPatchWeight cutoff p x = 0 := by
  simp [trigPatchWeight, h]

theorem trigExteriorWeight_eq_one_of_all_cutoff_eq_zero {X ι : Type*} [Fintype ι]
    (cutoff : ι → X → ℝ) (x : X) (h : ∀ p, cutoff p x = 0) :
    trigExteriorWeight cutoff x = 1 := by
  simp [trigExteriorWeight, h]

theorem trigExteriorWeight_eq_cos_of_unique {X ι : Type*} [Fintype ι]
    (cutoff : ι → X → ℝ) (x : X) (p : ι)
    (hunique : ∀ q, q ≠ p → cutoff q x = 0) :
    trigExteriorWeight cutoff x = Real.cos ((Real.pi / 2) * cutoff p x) := by
  classical
  unfold trigExteriorWeight
  rw [Finset.sum_eq_single p]
  · ring
  · intro q _hq hqp
    simp [hunique q hqp]
  · simp

/-- Exact square partition for a pairwise pointwise-disjoint finite family. -/
theorem trig_square_partition {X ι : Type*} [Fintype ι]
    (cutoff : ι → X → ℝ)
    (hdisjoint : ∀ x p q, p ≠ q → cutoff p x = 0 ∨ cutoff q x = 0)
    (x : X) :
    trigExteriorWeight cutoff x ^ 2 +
        ∑ p : ι, trigPatchWeight cutoff p x ^ 2 = 1 := by
  classical
  by_cases hactive : ∃ p, cutoff p x ≠ 0
  · obtain ⟨p, hp⟩ := hactive
    have hunique : ∀ q, q ≠ p → cutoff q x = 0 := by
      intro q hqp
      rcases hdisjoint x p q hqp.symm with h | h
      · exact (hp h).elim
      · exact h
    rw [trigExteriorWeight_eq_cos_of_unique cutoff x p hunique]
    have hsum : ∑ q : ι, trigPatchWeight cutoff q x ^ 2 =
        trigPatchWeight cutoff p x ^ 2 := by
      rw [Finset.sum_eq_single p]
      · intro q _hq hqp
        simp [trigPatchWeight_eq_zero_of_cutoff_eq_zero cutoff q x (hunique q hqp)]
      · simp
    rw [hsum]
    unfold trigPatchWeight
    nlinarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * cutoff p x)]
  · push_neg at hactive
    rw [trigExteriorWeight_eq_one_of_all_cutoff_eq_zero cutoff x hactive]
    simp [trigPatchWeight, hactive]

theorem trigPatchWeight_contDiff
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℕ∞) (cutoff : ι → E → ℝ) (hcutoff : ∀ p, ContDiff ℝ q (cutoff p))
    (p : ι) : ContDiff ℝ q (trigPatchWeight cutoff p) := by
  unfold trigPatchWeight
  fun_prop

theorem trigExteriorWeight_contDiff
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (q : ℕ∞) (cutoff : ι → E → ℝ) (hcutoff : ∀ p, ContDiff ℝ q (cutoff p)) :
    ContDiff ℝ q (trigExteriorWeight cutoff) := by
  unfold trigExteriorWeight
  fun_prop

/-- A scaled jet bound for a cutoff in `[0,1]` gives a deterministic scaled jet bound for
its sine square weight. -/
theorem exists_trigPatchWeight_jet_budget (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀
      {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {t : ℝ} {cutoff : ι → E → ℝ} {p : ι} {x : E},
      HasScaledJetBoundAt q t M (cutoff p) x →
      cutoff p x ∈ Set.Icc 0 1 →
      HasScaledJetBoundAt q t B (trigPatchWeight cutoff p) x := by
  obtain ⟨C, hC, hCbound⟩ :=
    exists_uniform_scalar_jet_bound_on_Icc q
      (show ContDiff ℝ q (fun y : ℝ ↦ Real.sin ((Real.pi / 2) * y)) by fun_prop) 0 1
  let B₀ : ℝ := (Nat.factorial q : ℝ) * C * (M + 1) ^ q
  let B : ℝ := B₀ + 1
  have hraw : 0 ≤ B₀ := by
    dsimp [B₀]
    exact mul_nonneg (mul_nonneg (by positivity) hC.le)
      (pow_nonneg (by linarith) q)
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro E ι _ _ t cutoff p x hcut hx
  have hjet := hcut.comp_scalar_of_Icc
    (show ContDiff ℝ q (fun y : ℝ ↦ Real.sin ((Real.pi / 2) * y)) by fun_prop)
    hx hC.le hCbound
  refine ⟨hjet.1, hjet.2.1, by dsimp [B]; linarith, ?_⟩
  intro j hj
  exact (hjet.2.2.2 j hj).trans (by dsimp [B, B₀]; linarith)

end OptimalConvergenceRates.AverageCase.UpperBounds
