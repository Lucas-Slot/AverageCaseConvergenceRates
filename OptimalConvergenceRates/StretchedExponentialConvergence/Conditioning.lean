import OptimalConvergenceRates.StretchedExponentialConvergence.CosineLift
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Explicit conditioning of the cosine lift

Neighborhoods are balls for the canonical sup metric on the product unit torus.
Hessian inequalities are evaluated on real representatives using the Euclidean
quadratic form `∑ i, (v i)^2`. All representatives are covered by the hypothesis.
-/

open MvPolynomial MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

local instance conditioningCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- A Hessian lower bound with respect to the Euclidean quadratic form. -/
def PeriodicHessianLowerBound (p : MvPolynomial (Fin n) ℝ) (lam : ℝ)
    (y : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, lam * ∑ i, (v i) ^ 2 ≤
    iteratedFDeriv ℝ 2 (periodicCosineLift p) y (fun _ ↦ v)

/-- A finite collection of all lifted minima, with separated conditioned neighborhoods. -/
structure ConditionedMinimizers (p : MvPolynomial (Fin n) ℝ)
    (Z : Finset (UnitAddTorus (Fin n))) (α β lam : ℝ) : Prop where
  nonempty : Z.Nonempty
  minimum_iff : ∀ y, cosineLift p y = polyMin p ↔ y ∈ Z
  disjoint : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α)
  hessian : ∀ z ∈ Z, ∀ y : Fin n → ℝ,
    (fun i ↦ (y i : UnitAddCircle)) ∈ ball z α → PeriodicHessianLowerBound p lam y
  gap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ centeredCosineLift p y

/-- The public conditioning predicate exposes only the radius, gap, and Hessian bound. -/
structure CubeLiftConditioned (p : MvPolynomial (Fin n) ℝ) (α β lam : ℝ) : Prop where
  radius_pos : 0 < α
  radius_lt_half : α < 1 / 2
  gap_pos : 0 < β
  hessian_pos : 0 < lam
  minimizers : ∃ Z : Finset (UnitAddTorus (Fin n)), ConditionedMinimizers p Z α β lam

/-- A unit-circle ball of radius below half a period has length twice its radius. -/
theorem volume_unitCircle_ball (z : UnitAddCircle) {α : ℝ} (hα : α < 1 / 2) :
    volume (ball z α) = ENNReal.ofReal (2 * α) := by
  rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (x := z) (ε := α)),
    AddCircle.volume_closedBall, min_eq_right (by linarith)]

/-- The probability Haar volume of a small sup-metric torus ball is `(2*α)^n`. -/
theorem volume_unitTorus_ball (z : UnitAddTorus (Fin n)) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    volume (ball z α) = ENNReal.ofReal ((2 * α) ^ n) := by
  rw [MeasureTheory.volume_pi_ball z hα₀]
  simp_rw [volume_unitCircle_ball _ hα₁]
  simp [ENNReal.ofReal_pow, le_of_lt hα₀]

/-- Packing removes the number of minimizers from the quantitative constants. -/
theorem torus_disjoint_balls_card_mul_le_one
    (Z : Finset (UnitAddTorus (Fin n))) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α)) :
    (Z.card : ℝ) * (2 * α) ^ n ≤ 1 := by
  have hm : volume (⋃ z ∈ Z, ball z α) =
      ∑ z ∈ Z, volume (ball z α) :=
    measure_biUnion_finset hd (fun _ _ ↦ measurableSet_ball)
  have hbound : (∑ z ∈ Z, volume (ball z α)) ≤ (1 : ℝ≥0∞) := by
    rw [← hm]
    exact prob_le_one
  simp_rw [volume_unitTorus_ball _ hα₀ hα₁] at hbound
  have hreal : ENNReal.ofReal ((Z.card : ℝ) * (2 * α) ^ n) ≤ 1 := by
    simpa [ENNReal.ofReal_mul, ENNReal.ofReal_pow, le_of_lt hα₀] using hbound
  exact ENNReal.ofReal_le_one.mp hreal

/-- Every witnessing minimizer set satisfies the same parameter-only packing bound. -/
theorem ConditionedMinimizers.card_mul_le_one {p : MvPolynomial (Fin n) ℝ}
    {Z : Finset (UnitAddTorus (Fin n))} {α β lam : ℝ}
    (hZ : ConditionedMinimizers p Z α β lam) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    (Z.card : ℝ) * (2 * α) ^ n ≤ 1 :=
  torus_disjoint_balls_card_mul_le_one Z hα₀ hα₁ hZ.disjoint

/-- Torus points admit real representatives in every coordinate. -/
theorem exists_real_torus_representative (z : UnitAddTorus (Fin n)) :
    ∃ y : Fin n → ℝ, (fun i ↦ (y i : UnitAddCircle)) = z := by
  choose y hy using fun i ↦ QuotientAddGroup.mk_surjective (z i)
  exact ⟨y, funext hy⟩

/-- A positive Hessian lower bound on a nonempty neighborhood excludes constants. -/
theorem CubeLiftConditioned.ne_const {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (h : CubeLiftConditioned p α β lam) (hn : 0 < n) (c : ℝ) : p ≠ C c := by
  intro hp
  obtain ⟨Z, hZ⟩ := h.minimizers
  obtain ⟨z, hz⟩ := hZ.nonempty
  obtain ⟨y, hy⟩ := exists_real_torus_representative z
  have hyball : (fun i ↦ (y i : UnitAddCircle)) ∈ ball z α := by
    rw [hy]
    exact mem_ball_self h.radius_pos
  have hH := hZ.hessian z hz y hyball
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i 1
  have hv := hH v
  have hconst : periodicCosineLift p = fun _ ↦ c := by
    funext t
    simp only [hp, periodicCosineLift, eval_C]
  rw [hconst, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)] at hv
  have hsum : (∑ j : Fin n, (v j) ^ 2) = (1 : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j hj hji
      simp [v, Pi.single_eq_of_ne hji]
    · simp
  simp only [hsum, mul_one, Pi.zero_apply, zero_apply] at hv
  exact (not_le_of_gt h.hessian_pos) hv

end OptimalConvergenceRates.StretchedExponentialConvergence
