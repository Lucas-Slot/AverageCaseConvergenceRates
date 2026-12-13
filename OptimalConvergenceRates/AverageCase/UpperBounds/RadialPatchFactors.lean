import OptimalConvergenceRates.AverageCase.UpperBounds.NaturalScaleProduct
import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventSmoothFactors

/-! Exact smooth patch factors using the compact radial exterior root. -/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The exterior weight times the compact radial square root.  Unlike the original ambient
extension, this factor is radially flat on the sphere and has sharp natural-scale jets. -/
def sphereRadialExteriorFactor {d D : ℕ} (G : Form (d + 1) D)
    (a beta0 t : ℝ) [Fintype (SphereLocalMinimum G)]
    (x : Fin (d + 1) → ℝ) : ℝ :=
  sphereExteriorWeight G a t x * centeredCompactRadialRoot G beta0 t x

theorem sphereRadialExteriorFactor_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ}
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)] :
    ContDiff ℝ q (sphereRadialExteriorFactor G a beta0 t) := by
  unfold sphereRadialExteriorFactor
  exact (sphereExteriorWeight_contDiff G a t).mul
    (centeredCompactRadialRoot_contDiff G hbeta0 ht)

theorem sphereRadialExteriorFactor_sq {d D : ℕ}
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
    sphereRadialExteriorFactor G a beta0 t x ^ 2 =
      sphereExteriorWeight G a t x ^ 2 * centeredFormEvaluation G x := by
  by_cases hw : sphereExteriorWeight G a t x = 0
  · simp [sphereRadialExteriorFactor, hw]
  · have houtside := core_distance_of_sphereExteriorWeight_ne_zero
      G ha ht hdisjoint x hw
    have hxgap : beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x := by
      rw [centeredCompactRadialEvaluation_eq_on_sphere G hx]
      exact hgap x hx houtside
    have hsquare : centeredCompactRadialRoot G beta0 t x ^ 2 =
        centeredCompactRadialEvaluation G x := by
      have ha0 : 0 < beta0 * t ^ 3 / 4 := by positivity
      have htwo : 2 * (beta0 * t ^ 3 / 4) ≤ centeredCompactRadialEvaluation G x := by
        have hgap0 : 0 < beta0 * t ^ 3 := by positivity
        linarith
      unfold centeredCompactRadialRoot
      rw [safeSqrt_eq_sqrt ha0 htwo, Real.sq_sqrt]
      exact hxgap.trans' (mul_pos hbeta0 (pow_pos ht 3)).le
    rw [sphereRadialExteriorFactor, mul_pow, hsquare,
      centeredCompactRadialEvaluation_eq_on_sphere G hx]

theorem goodEvent_radialFinitePatchFactor_exact {d D : ℕ}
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
        finitePatchFactor (sphereRadialExteriorFactor G a beta0 t)
          (spherePatchWeight G a t)
          (fun p ↦ centeredPolynomialRoot G.toMvPolynomial p.1)
          (sphereLocalQuadraticFactor G) j x ^ 2 = centeredFormEvaluation G x := by
  apply finitePatchFactor_exact_weighted
    (F := centeredFormEvaluation G)
    (exteriorWeight := sphereExteriorWeight G a t)
  · exact trig_square_partition (sphereLocalMinimumCutoff G a t)
      (fun y p r hpr ↦ hdisjoint p r hpr y) x
  · exact sphereRadialExteriorFactor_sq G ha hbeta0 ht hdisjoint hgap x hx
  · intro p hpweight
    exact hlocal p x hx
      (cutoff_ne_zero_of_spherePatchWeight_ne_zero G a t p x hpweight)

theorem goodEvent_radialFinitePatchFactor_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) {a beta0 t : ℝ}
    (hbeta0 : 0 < beta0) (ht : 0 < t)
    [Fintype (SphereLocalMinimum G)]
    (j : FinitePatchFactorIndex (SphereLocalMinimum G) d) :
    ContDiff ℝ q
      (finitePatchFactor (sphereRadialExteriorFactor G a beta0 t)
        (spherePatchWeight G a t)
        (fun p ↦ centeredPolynomialRoot G.toMvPolynomial p.1)
        (sphereLocalQuadraticFactor G) j) := by
  cases j with
  | none => exact sphereRadialExteriorFactor_contDiff G hbeta0 ht
  | some pr =>
      rcases pr with ⟨p, r⟩
      cases r with
      | none => exact (spherePatchWeight_contDiff G a t p).mul contDiff_const
      | some r =>
          exact (spherePatchWeight_contDiff G a t p).mul (sphereLocalQuadraticFactor_contDiff G p r)

/-- Ordinary scale-`t` scalar jets automatically satisfy the weaker squared natural scale. -/
theorem HasScaledJetBoundAt.naturalScale_sq {m q : ℕ} {t B : ℝ}
    {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : HasScaledJetBoundAt q t B f x) (ht1 : t ≤ 1) :
    ∀ j, j ≤ q →
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ B ^ 2 := by
  intro j hj
  let Rj : ℝ := ‖iteratedFDeriv ℝ j f x‖
  have hscaled := hf.2.2.2 j hj
  have hnonneg : 0 ≤ Rj * t ^ j :=
    mul_nonneg (by dsimp [Rj]; exact norm_nonneg _) (pow_nonneg hf.2.1.le _)
  have hsq : (Rj * t ^ j) ^ 2 ≤ B ^ 2 := by
    change Rj * t ^ j ≤ B at hscaled
    nlinarith
  have hpow : t ^ (3 * j) ≤ t ^ (2 * j) :=
    pow_le_pow_of_le_one hf.2.1.le ht1 (by omega)
  change t ^ (3 * j) * Rj ^ 2 ≤ B ^ 2
  calc
    t ^ (3 * j) * Rj ^ 2 ≤ t ^ (2 * j) * Rj ^ 2 := by
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    _ = (Rj * t ^ j) ^ 2 := by
      rw [show 2 * j = j + j by omega, pow_add, mul_pow]
      ring
    _ ≤ B ^ 2 := hsq

end OptimalConvergenceRates.AverageCase.UpperBounds
