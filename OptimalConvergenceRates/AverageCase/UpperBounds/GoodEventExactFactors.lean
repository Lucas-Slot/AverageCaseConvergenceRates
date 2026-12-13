import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventPatchSystem
import OptimalConvergenceRates.AverageCase.UpperBounds.FinitePatchAssembly

/-!
# Exact global factors from the good-event patch system

The exterior factor uses a globally smooth safe square root.  On the sphere it agrees with the
ordinary root wherever the exterior weight is nonzero; on every core where this agreement might
fail, the exterior weight is exactly zero.  This gives an exact finite square factorization.
-/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

def spherePatchWeight {d D : ℕ} (G : Form (d + 1) D) (a t : ℝ)
    (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ) : ℝ :=
  trigPatchWeight (sphereLocalMinimumCutoff G a t) p x

def sphereExteriorWeight {d D : ℕ} (G : Form (d + 1) D) (a t : ℝ)
    [Fintype (SphereLocalMinimum G)] (x : Fin (d + 1) → ℝ) : ℝ :=
  trigExteriorWeight (sphereLocalMinimumCutoff G a t) x

def centeredFormEvaluation {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval x
    (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial))

/-- The globally smooth exterior factor.  Its safe square root threshold is half the proven
exterior gap, so it agrees with the ordinary square root wherever the exterior weight survives. -/
def sphereExteriorFactor {d D : ℕ} (G : Form (d + 1) D) (a beta0 t : ℝ)
    [Fintype (SphereLocalMinimum G)] (x : Fin (d + 1) → ℝ) : ℝ :=
  sphereExteriorWeight G a t x *
    safeSqrt ((beta0 * t ^ 3) / 2) (centeredFormEvaluation G x)

theorem spherePatchWeight_eq_zero_of_cutoff_eq_zero {d D : ℕ}
    (G : Form (d + 1) D) (a t : ℝ) (p : SphereLocalMinimum G)
    (x : Fin (d + 1) → ℝ) (h : sphereLocalMinimumCutoff G a t p x = 0) :
    spherePatchWeight G a t p x = 0 :=
  trigPatchWeight_eq_zero_of_cutoff_eq_zero _ p x h

theorem cutoff_ne_zero_of_spherePatchWeight_ne_zero {d D : ℕ}
    (G : Form (d + 1) D) (a t : ℝ) (p : SphereLocalMinimum G)
    (x : Fin (d + 1) → ℝ) (h : spherePatchWeight G a t p x ≠ 0) :
    sphereLocalMinimumCutoff G a t p x ≠ 0 := by
  intro hzero
  exact h (spherePatchWeight_eq_zero_of_cutoff_eq_zero G a t p x hzero)

theorem sphereExteriorWeight_eq_zero_of_core {d D : ℕ}
    (G : Form (d + 1) D) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (hdisjoint : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      ∀ x : Fin (d + 1) → ℝ,
        sphereLocalMinimumCutoff G a t p x = 0 ∨
          sphereLocalMinimumCutoff G a t r x = 0)
    (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ)
    (hx : dist x p.1 ≤ (a * t) / 2) :
    sphereExteriorWeight G a t x = 0 := by
  have hcut : sphereLocalMinimumCutoff G a t p x = 1 :=
    sphereLocalMinimumCutoff_eq_one G (mul_pos ha ht) p x hx
  have hunique : ∀ q, q ≠ p → sphereLocalMinimumCutoff G a t q x = 0 := by
    intro q hqp
    rcases hdisjoint p q hqp.symm x with hpzero | hqzero
    · rw [hcut] at hpzero
      norm_num at hpzero
    · exact hqzero
  rw [sphereExteriorWeight, trigExteriorWeight_eq_cos_of_unique
    (sphereLocalMinimumCutoff G a t) x p hunique, hcut]
  simp

theorem core_distance_of_sphereExteriorWeight_ne_zero {d D : ℕ}
    (G : Form (d + 1) D) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (hdisjoint : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      ∀ x : Fin (d + 1) → ℝ,
        sphereLocalMinimumCutoff G a t p x = 0 ∨
          sphereLocalMinimumCutoff G a t r x = 0)
    (x : Fin (d + 1) → ℝ) (hx : sphereExteriorWeight G a t x ≠ 0) :
    ∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1 := by
  intro p
  by_contra hdist
  exact hx (sphereExteriorWeight_eq_zero_of_core G ha ht hdisjoint p x
    (not_le.mp hdist).le)

theorem sphereExteriorFactor_sq {d D : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ} (ha : 0 < a)
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (hdisjoint : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      ∀ x : Fin (d + 1) → ℝ,
        sphereLocalMinimumCutoff G a t p x = 0 ∨
          sphereLocalMinimumCutoff G a t r x = 0)
    (hgap : ∀ x ∈ sphereSet (d + 1),
      (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
      beta0 * t ^ 3 ≤ centeredFormEvaluation G x)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ sphereSet (d + 1)) :
    sphereExteriorFactor G a beta0 t x ^ 2 =
      sphereExteriorWeight G a t x ^ 2 * centeredFormEvaluation G x := by
  by_cases hw : sphereExteriorWeight G a t x = 0
  · simp [sphereExteriorFactor, hw]
  · have houtside := core_distance_of_sphereExteriorWeight_ne_zero
      G ha ht hdisjoint x hw
    have hpositive : 0 < (beta0 * t ^ 3) / 2 := by positivity
    have hsqrt : safeSqrt ((beta0 * t ^ 3) / 2) (centeredFormEvaluation G x) =
        Real.sqrt (centeredFormEvaluation G x) := by
      apply safeSqrt_eq_sqrt hpositive
      convert hgap x hx houtside using 1 <;> ring
    rw [sphereExteriorFactor, hsqrt, mul_pow, Real.sq_sqrt]
    exact centerAtSphereMin_nonnegative G.toMvPolynomial x hx

/-- Variant of finite patch assembly in which the exterior factor has already absorbed its
weight. -/
theorem finitePatchFactor_exact_weighted {X ι : Type*} [Fintype ι] {d : ℕ}
    (F exteriorWeight exteriorFactor : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ) (x : X)
    (hpartition : exteriorWeight x ^ 2 + ∑ p : ι, cutoff p x ^ 2 = 1)
    (hexterior : exteriorFactor x ^ 2 = exteriorWeight x ^ 2 * F x)
    (hlocal : ∀ p, cutoff p x ≠ 0 →
      base p ^ 2 + ∑ r : Fin d, localFactor p r x ^ 2 = F x) :
    ∑ j : FinitePatchFactorIndex ι d,
        finitePatchFactor exteriorFactor cutoff base localFactor j x ^ 2 = F x := by
  rw [sum_finitePatchFactor_sq, hexterior]
  have hpatch (p : ι) :
      (cutoff p x * base p) ^ 2 +
          ∑ r : Fin d, (cutoff p x * localFactor p r x) ^ 2 =
        cutoff p x ^ 2 * F x := by
    by_cases hp : cutoff p x = 0
    · simp [hp]
    · rw [show (cutoff p x * base p) ^ 2 = cutoff p x ^ 2 * base p ^ 2 by ring]
      simp_rw [show (cutoff p x * localFactor p _ x) ^ 2 =
        cutoff p x ^ 2 * localFactor p _ x ^ 2 by ring]
      rw [← Finset.mul_sum, ← mul_add, hlocal p hp]
  calc
    exteriorWeight x ^ 2 * F x + ∑ p : ι, (cutoff p x * base p) ^ 2 +
          ∑ p : ι, ∑ r : Fin d, (cutoff p x * localFactor p r x) ^ 2 =
        exteriorWeight x ^ 2 * F x +
          ∑ p : ι, ((cutoff p x * base p) ^ 2 +
            ∑ r : Fin d, (cutoff p x * localFactor p r x) ^ 2) := by
      rw [Finset.sum_add_distrib]
      ring
    _ = exteriorWeight x ^ 2 * F x +
          ∑ p : ι, cutoff p x ^ 2 * F x := by
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦ hpatch p
    _ = F x := by
      rw [← Finset.sum_mul, ← add_mul, hpartition]
      ring

theorem goodEvent_finitePatchFactor_exact {d D : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ} (ha : 0 < a)
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (hdisjoint : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      ∀ x : Fin (d + 1) → ℝ,
        sphereLocalMinimumCutoff G a t p x = 0 ∨
          sphereLocalMinimumCutoff G a t r x = 0)
    (hlocal : ∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
      x ∈ sphereSet (d + 1) → sphereLocalMinimumCutoff G a t p x ≠ 0 →
      centeredPolynomialRoot G.toMvPolynomial p.1 ^ 2 +
          ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
        centeredFormEvaluation G x)
    (hgap : ∀ x ∈ sphereSet (d + 1),
      (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
      beta0 * t ^ 3 ≤ centeredFormEvaluation G x)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ sphereSet (d + 1)) :
    ∑ j : FinitePatchFactorIndex (SphereLocalMinimum G) d,
        finitePatchFactor (sphereExteriorFactor G a beta0 t)
          (spherePatchWeight G a t)
          (fun p ↦ centeredPolynomialRoot G.toMvPolynomial p.1)
          (sphereLocalQuadraticFactor G) j x ^ 2 = centeredFormEvaluation G x := by
  apply finitePatchFactor_exact_weighted
    (F := centeredFormEvaluation G)
    (exteriorWeight := sphereExteriorWeight G a t)
  · exact trig_square_partition (sphereLocalMinimumCutoff G a t)
      (fun y p r hpr ↦ hdisjoint p r hpr y) x
  · exact sphereExteriorFactor_sq G ha hbeta0 ht hdisjoint hgap x hx
  · intro p hpweight
    exact hlocal p x hx
      (cutoff_ne_zero_of_spherePatchWeight_ne_zero G a t p x hpweight)

end OptimalConvergenceRates.AverageCase.UpperBounds
