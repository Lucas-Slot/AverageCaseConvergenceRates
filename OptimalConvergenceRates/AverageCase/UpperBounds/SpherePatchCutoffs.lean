import OptimalConvergenceRates.AverageCase.UpperBounds.SphereLocalMinimaSeparation
import OptimalConvergenceRates.AverageCase.UpperBounds.DisjointSquarePartition

/-!
# Disjoint intrinsic sphere-minimum cutoffs

Good local minima are intrinsically separated at scale `t`.  Ambient rescalings of one fixed
smooth bump therefore give pairwise-disjoint patches.  Their derivative bounds are uniform in
the objective, the scale, the minimum, and the ambient evaluation point.
-/

open Finset Set Metric
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- The intrinsic type of sphere local minima of a form. -/
abbrev SphereLocalMinimum {d D : ℕ} (G : Form (d + 1) D) :=
  sphereLocalMinimizerSet G.toMvPolynomial

/-- Ambient smooth cutoff centered at an intrinsic local minimum. -/
def sphereLocalMinimumCutoff {d D : ℕ} (G : Form (d + 1) D)
    (a t : ℝ) (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ) : ℝ :=
  scaledPatchCutoff (Fin (d + 1) → ℝ) a t p.1 x

theorem sphereLocalMinimumCutoff_nonneg {d D : ℕ} (G : Form (d + 1) D)
    (a t : ℝ) (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ) :
    0 ≤ sphereLocalMinimumCutoff G a t p x :=
  scaledPatchCutoff_nonneg _ _ _ _ _

theorem sphereLocalMinimumCutoff_le_one {d D : ℕ} (G : Form (d + 1) D)
    (a t : ℝ) (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ) :
    sphereLocalMinimumCutoff G a t p x ≤ 1 :=
  scaledPatchCutoff_le_one _ _ _ _ _

theorem sphereLocalMinimumCutoff_eq_one {d D : ℕ} (G : Form (d + 1) D)
    {a t : ℝ} (hat : 0 < a * t) (p : SphereLocalMinimum G)
    (x : Fin (d + 1) → ℝ) (hx : dist x p.1 ≤ (a * t) / 2) :
    sphereLocalMinimumCutoff G a t p x = 1 :=
  scaledPatchCutoff_eq_one _ hat p.1 x hx

theorem dist_lt_of_sphereLocalMinimumCutoff_ne_zero {d D : ℕ}
    (G : Form (d + 1) D) {a t : ℝ} (hat : 0 < a * t)
    (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ)
    (hx : sphereLocalMinimumCutoff G a t p x ≠ 0) :
    dist x p.1 < a * t :=
  dist_lt_of_scaledPatchCutoff_ne_zero _ hat p.1 x hx

/-- One deterministic radius and jet budget give pairwise-disjoint ambient cutoffs around all
good-event sphere local minima. -/
theorem exists_uniform_goodEvent_sphereLocalMinimumCutoffs
    {d D : ℕ} (hd : 0 < d) (q : ℕ) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ 1 / 16 ∧ 0 < B ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          HasScaledJetBoundAt q t B (sphereLocalMinimumCutoff G a t p) x) ∧
        (∀ (p r : SphereLocalMinimum G), p ≠ r →
          ∀ x : Fin (d + 1) → ℝ,
            sphereLocalMinimumCutoff G a t p x = 0 ∨
              sphereLocalMinimumCutoff G a t r x = 0) := by
  obtain ⟨ρ, hρ, hρquarter, hsep⟩ :=
    exists_uniform_sphereLocalMinimizer_separation (D := D) hd
  let a : ℝ := ρ / 4
  have ha : 0 < a := div_pos hρ (by norm_num)
  have ha16 : a ≤ 1 / 16 := by
    dsimp [a]
    linarith
  obtain ⟨B, hB, hjet⟩ :=
    exists_scaledPatchCutoff_jet_bound (Fin (d + 1) → ℝ) q ha
  refine ⟨a, B, ha, ha16, hB, ?_⟩
  intro G t hunit hgood ht ht1
  constructor
  · intro p x
    exact hjet t p.1 x ht
  · intro p r hpr x
    by_contra hboth
    push Not at hboth
    have hat : 0 < a * t := mul_pos ha ht
    have hpx : dist x p.1 < a * t :=
      dist_lt_of_sphereLocalMinimumCutoff_ne_zero G hat p x hboth.1
    have hrx : dist x r.1 < a * t :=
      dist_lt_of_sphereLocalMinimumCutoff_ne_zero G hat r x hboth.2
    have hprval : p.1 ≠ r.1 := by
      intro h
      apply hpr
      exact Subtype.ext h
    have hfar := hsep G t hunit hgood ht ht1 p.1 p.2 r.1 r.2 hprval
    have hnear : ‖r.1 - p.1‖ < 2 * a * t := by
      calc
        ‖r.1 - p.1‖ = dist p.1 r.1 := by simp [dist_eq_norm, norm_sub_rev]
        _ ≤ dist p.1 x + dist x r.1 := dist_triangle _ _ _
        _ < a * t + a * t := add_lt_add (by simpa [dist_comm] using hpx) hrx
        _ = 2 * a * t := by ring
    have htwoa : 2 * a < ρ := by
      dsimp [a]
      linarith
    have : ‖r.1 - p.1‖ < ρ * t := by
      exact hnear.trans_le (by
        apply mul_le_mul_of_nonneg_right htwoa.le ht.le)
    exact (not_lt_of_ge hfar.le) this

end OptimalConvergenceRates.AverageCase.UpperBounds
