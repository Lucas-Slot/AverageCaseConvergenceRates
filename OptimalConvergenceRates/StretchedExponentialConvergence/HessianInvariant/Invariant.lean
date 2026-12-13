import OptimalConvergenceRates.StretchedExponentialConvergence.Conditioning
import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylor

/-!
# Hessian conditioning at all local minima

The public hypothesis concerns every local minimum of the cosine lift and every
real representative. Radius, separation, finiteness, and exterior gap are derived later.
-/

noncomputable section

open MvPolynomial Metric Set
open scoped Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ}

/-- Uniform Euclidean Hessian lower bound at all local minima of the cosine lift. -/
def CubeLiftLocalMinHessian (p : MvPolynomial (Fin n) ℝ) (t : ℝ) : Prop :=
  ∀ z : UnitAddTorus (Fin n), IsLocalMin (cosineLift p) z →
    ∀ y : Fin n → ℝ, (fun i ↦ (y i : UnitAddCircle)) = z →
      PeriodicHessianLowerBound p t y

/-- Explicit quadratic-Hessian Lipschitz budget for the coordinate sup norm. -/
def hessianLipschitzBudget (n D : ℕ) (U : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * U * (2 * Real.pi * D) ^ 3

/-- Radius with room for separation and fixed-center normalization. -/
def hessianRadius (n D : ℕ) (U t : ℝ) : ℝ :=
  t / (16 * (1 + hessianLipschitzBudget n D U))

/-- Exterior gap derived from the local Hessian and the radius. -/
def hessianGap (n D : ℕ) (U t : ℝ) : ℝ :=
  t * hessianRadius n D U t ^ 2 / 16

/-- A finite list of all local minima, including positive local minima. -/
structure ConditionedLocalMinima (p : MvPolynomial (Fin n) ℝ)
    (Z : Finset (UnitAddTorus (Fin n))) (α β lam : ℝ) : Prop where
  nonempty : Z.Nonempty
  localMinimum_iff : ∀ z, IsLocalMin (cosineLift p) z ↔ z ∈ Z
  disjoint : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ ball z α)
  hessian : ∀ z ∈ Z, ∀ y : Fin n → ℝ,
    (fun i ↦ (y i : UnitAddCircle)) ∈ ball z α → PeriodicHessianLowerBound p lam y
  gap : ∀ y, (∀ z ∈ Z, y ∉ ball z (α / 2)) → β ≤ centeredCosineLift p y

theorem hessianLipschitzBudget_nonneg (n D : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ hessianLipschitzBudget n D U := by
  unfold hessianLipschitzBudget
  positivity

theorem hessianRadius_pos (n D : ℕ) {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) :
    0 < hessianRadius n D U t := by
  unfold hessianRadius
  exact div_pos ht (mul_pos (by norm_num) (by linarith [hessianLipschitzBudget_nonneg n D hU]))

theorem hessianRadius_le (n D : ℕ) {U t : ℝ} (hU : 0 ≤ U) (ht : 0 ≤ t) :
    hessianRadius n D U t ≤ t / 16 := by
  unfold hessianRadius
  apply div_le_div_of_nonneg_left ht (by norm_num)
  nlinarith [hessianLipschitzBudget_nonneg n D hU]

theorem hessianRadius_lt_half (n D : ℕ) {U t : ℝ} (hU : 0 ≤ U)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) : hessianRadius n D U t < 1 / 2 := by
  have h := hessianRadius_le n D hU ht
  linarith

theorem hessianGap_pos (n D : ℕ) {U t : ℝ} (hU : 0 ≤ U) (ht : 0 < t) :
    0 < hessianGap n D U t := by
  unfold hessianGap
  exact div_pos (mul_pos ht (sq_pos_of_pos (hessianRadius_pos n D hU ht))) (by norm_num)

theorem hessianGap_eq (n D : ℕ) (U t : ℝ) :
    hessianGap n D U t = t ^ 3 / (4096 * (1 + hessianLipschitzBudget n D U) ^ 2) := by
  unfold hessianGap hessianRadius
  field_simp
  ring

/-- Pulling a torus local minimum back along the quotient gives stationarity. -/
theorem periodicCosineLift_fderiv_eq_zero_of_localMin (p : MvPolynomial (Fin n) ℝ)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (y : Fin n → ℝ) (hy : (fun i ↦ (y i : UnitAddCircle)) = z) :
    fderiv ℝ (periodicCosineLift p) y = 0 := by
  have hlocal : IsLocalMin (fun y : Fin n → ℝ ↦
      cosineLift p (fun i ↦ (y i : UnitAddCircle))) y :=
    IsLocalMin.comp_continuous (f := cosineLift p)
      (g := fun y : Fin n → ℝ ↦ fun i ↦ (y i : UnitAddCircle))
      (hy.symm ▸ hz)
      (continuous_pi (fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_apply i))).continuousAt
  simpa only [cosineLift_coe] using hlocal.fderiv_eq_zero

theorem ConditionedLocalMinima.card_mul_le_one {p : MvPolynomial (Fin n) ℝ}
    {Z : Finset (UnitAddTorus (Fin n))} {α β lam : ℝ}
    (hZ : ConditionedLocalMinima p Z α β lam) (hα : 0 < α) (hαhalf : α < 1 / 2) :
    (Z.card : ℝ) * (2 * α) ^ n ≤ 1 :=
  torus_disjoint_balls_card_mul_le_one Z hα hαhalf hZ.disjoint

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
