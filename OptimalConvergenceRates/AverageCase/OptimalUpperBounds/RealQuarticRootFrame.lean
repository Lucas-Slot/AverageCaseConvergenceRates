import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticAxisPersistence
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinarySubstitution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AngularQuarticRoots

/-! Rotating a raw binary quartic into its real-root frame and characterizing its
positive transverse curvature independently of the chosen orthonormal coordinates. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ
private abbrev Quartic := Fin 5 → ℝ

private theorem quartic_value_sum (q : Quartic) (x y : ℝ) :
    binaryQuarticValue q x y = ∑ i : Fin 5, q i * (x ^ i.rev.val * y ^ i.val) := by
  simp [binaryQuarticValue, Fin.sum_univ_succ, Fin.val_rev]
  ring

theorem realQuarticAxisRow_value (q : Quartic) (e : Plane) (x y : ℝ) :
    binaryQuarticValue (realQuarticAxisRow q e) x y =
      binaryQuarticValue q (e 0 * x - e 1 * y) (e 1 * x + e 0 * y) := by
  let B := binaryFormChange 4 (vertexNormal e 0) (e 0) (vertexNormal e 1) (e 1)
  have hc (k : Fin 5) : (e 0*x-e 1*y)^k.rev.val * (e 1*x+e 0*y)^k.val =
      ∑ i : Fin 5, B i k * (y ^ i.rev.val * x ^ i.val) := by
    have H := congrArg (MvPolynomial.eval ![y, x]) (binary_substitution_polynomial
      4 (vertexNormal e 0) (e 0) (vertexNormal e 1) (e 1) k)
    simpa [B, map_mul, map_add, map_pow, map_sum, binaryBasisPolynomial, vertexNormal, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc] using H
  rw [quartic_value_sum, quartic_value_sum]
  calc
    _ = ∑ i : Fin 5, (B.mulVec q i) * (y ^ i.rev.val * x ^ i.val) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin 5 ↦ (B.mulVec q i) * (y^i.rev.val * x^i.val))]
      apply sum_congr rfl
      intro i _
      simp [realQuarticAxisRow, B, mul_comm]
    _ = ∑ i : Fin 5, ∑ k : Fin 5, q k * (B i k * (y^i.rev.val * x^i.val)) := by
      apply sum_congr rfl
      intro i _
      rw [Matrix.mulVec, dotProduct, sum_mul]
      exact sum_congr rfl fun k _ ↦ by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [hc, mul_sum]

/-- Fourth powers have a single zero line of multiplicity four. -/
def IsFourthPowerQuartic (q : Quartic) : Prop :=
  ∃ a b c : ℝ, ∀ x y, binaryQuarticValue q x y = c * (a * x + b * y) ^ 4

/-- At every unit root direction of a nonnegative quartic apart from fourth powers,
the transformed constant and first coefficients vanish and the second is positive. -/
theorem realQuarticAxisRow_at_root {q : Quartic} {e : Plane} (he : e 0^2+e 1^2 = 1)
    (hz : binaryQuarticValue q (e 0) (e 1) = 0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q x y) (hfour : ¬ IsFourthPowerQuartic q) :
    let a := realQuarticAxisRow q e
    a 0 = 0 ∧ a 1 = 0 ∧ 0 < a 2 ∧ a 3 ^ 2 ≤ 4 * a 2 * a 4 := by
  intro a
  have ha (x y : ℝ) := realQuarticAxisRow_value q e x y
  have ha₀ : a 0 = 0 := by
    have H : a 0 = binaryQuarticValue q (e 0) (e 1) := by
      simpa [a, binaryQuarticValue] using ha 1 0
    exact H.trans hz
  have hna (x y : ℝ) : 0 ≤ binaryQuarticValue a x y := by rw [show binaryQuarticValue a x y = _ from ha x y]; exact hn _ _
  obtain ⟨ha₁, ha₂, _, hd, hp⟩ := nonnegative_quartic_root ha₀ hna
  refine ⟨ha₀, ha₁, lt_of_le_of_ne ha₂ ?_, hd⟩
  intro h₂
  have h₃ : a 3 = 0 := by rw [← h₂] at hd; nlinarith only [hd, sq_nonneg (a 3)]
  apply hfour
  refine ⟨-e 1, e 0, a 4, ?_⟩
  intro x y
  let X := e 0*x+e 1*y
  let Y := -e 1*x+e 0*y
  have hx : e 0*X-e 1*Y=x := by dsimp [X, Y]; nlinarith only [congrArg (fun z : ℝ ↦ z*x) he]
  have hy : e 1*X+e 0*Y=y := by dsimp [X, Y]; nlinarith only [congrArg (fun z : ℝ ↦ z*y) he]
  have H := ha X Y
  rw [hx, hy] at H
  rw [← H, hp, ← h₂, h₃]
  dsimp [Y]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
