import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact finite assembly of localFactor square factors

This module isolates the algebraic part of the finite patch construction.  A square partition
of unity glues one exterior square root to, for every localFactor minimum, one constant-value factor
and a finite row of exact quadratic-increment factors.  The localFactor identity is only required
where its cutoff is nonzero.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Indices for the glued factor family: `none` is the exterior factor; at a patch, `none` is
the constant-value factor and `some r` is the `r`th localFactor quadratic factor. -/
abbrev FinitePatchFactorIndex (ι : Type*) (d : ℕ) := Option (ι × Option (Fin d))

/-- The scalar factors assembled from an exterior square root, finite cutoffs, and localFactor rows. -/
def finitePatchFactor {X ι : Type*} {d : ℕ}
    (exterior : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ) :
    FinitePatchFactorIndex ι d → X → ℝ
  | none => exterior
  | some (p, none) => fun x ↦ cutoff p x * base p
  | some (p, some r) => fun x ↦ cutoff p x * localFactor p r x

@[simp] theorem finitePatchFactor_none {X ι : Type*} {d : ℕ}
    (exterior : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ) (x : X) :
    finitePatchFactor exterior cutoff base localFactor none x = exterior x := rfl

@[simp] theorem finitePatchFactor_base {X ι : Type*} {d : ℕ}
    (exterior : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ) (p : ι) (x : X) :
    finitePatchFactor exterior cutoff base localFactor (some (p, none)) x =
      cutoff p x * base p := rfl

@[simp] theorem finitePatchFactor_local {X ι : Type*} {d : ℕ}
    (exterior : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ)
    (p : ι) (r : Fin d) (x : X) :
    finitePatchFactor exterior cutoff base localFactor (some (p, some r)) x =
      cutoff p x * localFactor p r x := rfl

/-- The sum over the sparse patch-factor type expands into the exterior square and the two
families of localFactor squares. -/
theorem sum_finitePatchFactor_sq {X ι : Type*} [Fintype ι] {d : ℕ}
    (exterior : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ) (x : X) :
    ∑ j : FinitePatchFactorIndex ι d,
        finitePatchFactor exterior cutoff base localFactor j x ^ 2 =
      exterior x ^ 2 + ∑ p : ι, (cutoff p x * base p) ^ 2 +
        ∑ p : ι, ∑ r : Fin d, (cutoff p x * localFactor p r x) ^ 2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  simp only [finitePatchFactor_none, finitePatchFactor_base, finitePatchFactor_local]
  rw [Finset.sum_add_distrib]
  ring

/-- Exact finite SOS assembly.  The exterior factor contributes `exteriorWeight * sqrt(F)`,
while a nonzero patch cutoff activates a localFactor identity splitting `F` into its value at the
minimum and the quadratic increment. -/
theorem finitePatchFactor_exact {X ι : Type*} [Fintype ι] {d : ℕ}
    (F exteriorWeight : X → ℝ) (cutoff : ι → X → ℝ)
    (base : ι → ℝ) (localFactor : ι → Fin d → X → ℝ)
    (exteriorRoot : X → ℝ)
    (hpartition : ∀ x, exteriorWeight x ^ 2 + ∑ p : ι, cutoff p x ^ 2 = 1)
    (hexterior : ∀ x, exteriorRoot x ^ 2 = F x)
    (hlocal : ∀ p x, cutoff p x ≠ 0 →
      base p ^ 2 + ∑ r : Fin d, localFactor p r x ^ 2 = F x) (x : X) :
    ∑ j : FinitePatchFactorIndex ι d,
        finitePatchFactor (fun y ↦ exteriorWeight y * exteriorRoot y)
          cutoff base localFactor j x ^ 2 = F x := by
  rw [sum_finitePatchFactor_sq]
  rw [mul_pow, hexterior]
  have hpatch (p : ι) :
      (cutoff p x * base p) ^ 2 +
          ∑ r : Fin d, (cutoff p x * localFactor p r x) ^ 2 =
        cutoff p x ^ 2 * F x := by
    by_cases hp : cutoff p x = 0
    · simp [hp]
    · rw [show (cutoff p x * base p) ^ 2 = cutoff p x ^ 2 * base p ^ 2 by ring]
      simp_rw [show (cutoff p x * localFactor p _ x) ^ 2 =
        cutoff p x ^ 2 * localFactor p _ x ^ 2 by ring]
      rw [← Finset.mul_sum, ← mul_add, hlocal p x hp]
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

end OptimalConvergenceRates.AverageCase.UpperBounds
