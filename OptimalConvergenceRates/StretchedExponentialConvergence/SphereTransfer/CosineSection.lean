import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.Invariant
import OptimalConvergenceRates.BaldiSlot2024.ScaledSchmudgen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Continuous local sections of the scaled cosine map

An arccosine branch through any chosen real preimage is continuous even at the
endpoints. It transports a local minimum of the periodic lift to a constrained
local minimum on the full scaled cube, including its boundary.
-/

noncomputable section

open MvPolynomial Set Filter
open scoped Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

theorem exists_scaledCosine_section (y : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g (2 * Real.cos (2 * Real.pi * y)) = y ∧
      ∀ x ∈ Icc (-2 : ℝ) 2, 2 * Real.cos (2 * Real.pi * g x) = x := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hcos := Real.cos_arccos (Real.neg_one_le_cos (2 * Real.pi * y))
    (Real.cos_le_one (2 * Real.pi * y))
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · refine ⟨fun x ↦ (2 * (k : ℝ) * Real.pi + Real.arccos (x / 2)) /
      (2 * Real.pi), by fun_prop, ?_, ?_⟩
    · simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [← hk]
      exact mul_div_cancel_left₀ y hpi
    · intro x hx
      rw [mul_div_cancel₀ _ hpi,
        show 2 * (k : ℝ) * Real.pi + Real.arccos (x / 2) =
          Real.arccos (x / 2) + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
      ring
  · refine ⟨fun x ↦ (2 * (k : ℝ) * Real.pi - Real.arccos (x / 2)) /
      (2 * Real.pi), by fun_prop, ?_, ?_⟩
    · simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [← hk]
      exact mul_div_cancel_left₀ y hpi
    · intro x hx
      rw [mul_div_cancel₀ _ hpi,
        show 2 * (k : ℝ) * Real.pi - Real.arccos (x / 2) =
          -Real.arccos (x / 2) + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg,
        Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]
      ring

/-- The coordinatewise scaled cosine map has a continuous section through each real point. -/
theorem exists_scaledCosineMap_section {n : ℕ} (y : Fin n → ℝ) :
    ∃ g : (Fin n → ℝ) → Fin n → ℝ, Continuous g ∧
      g (fun i ↦ 2 * cosineMap y i) = y ∧
      ∀ x ∈ ScaledHypercube 2 n, (fun i ↦ 2 * cosineMap (g x) i) = x := by
  choose g hg hbase hinv using fun i ↦ exists_scaledCosine_section (y i)
  refine ⟨fun x i ↦ g i (x i), continuous_pi (fun i ↦ (hg i).comp (continuous_apply i)),
    funext hbase, ?_⟩
  intro x hx
  exact funext (fun i ↦ hinv i (x i) ((ScaledHypercube_mem_iff 2 x).1 hx i))

theorem scaledCosineMap_mem_cube {n : ℕ} (y : Fin n → ℝ) :
    (fun i ↦ 2 * cosineMap y i) ∈ ScaledHypercube 2 n := by
  apply (ScaledHypercube_mem_iff 2 _).2
  intro i
  dsimp only [cosineMap]
  constructor
  · linarith [Real.neg_one_le_cos (2 * Real.pi * y i)]
  · linarith [Real.cos_le_one (2 * Real.pi * y i)]

/-- A torus local minimum maps to a constrained cube minimum, including at cosine endpoints. -/
theorem isLocalMinOn_scaledCube_of_cosineLift {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) {z : UnitAddTorus (Fin n)}
    (hz : IsLocalMin (cosineLift (polyScale 2 P)) z)
    (y : Fin n → ℝ) (hy : (fun i ↦ (y i : UnitAddCircle)) = z) :
    IsLocalMinOn (fun x ↦ eval x P) (ScaledHypercube 2 n)
      (fun i ↦ 2 * cosineMap y i) := by
  have hreal : IsLocalMin (periodicCosineLift (polyScale 2 P)) y := by
    have h := IsLocalMin.comp_continuous (f := cosineLift (polyScale 2 P))
      (g := fun y : Fin n → ℝ ↦ fun i ↦ (y i : UnitAddCircle))
      (hy.symm ▸ hz)
      (continuous_pi (fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_apply i))).continuousAt
    simpa only [Function.comp_def, cosineLift_coe] using h
  obtain ⟨g, hg, hbase, hinv⟩ := exists_scaledCosineMap_section y
  have hcomp : IsLocalMin (fun x ↦ periodicCosineLift (polyScale 2 P) (g x))
      (fun i ↦ 2 * cosineMap y i) :=
    IsLocalMin.comp_continuous (f := periodicCosineLift (polyScale 2 P)) (g := g)
      (hbase.symm ▸ hreal) hg.continuousAt
  change ∀ᶠ x in 𝓝[ScaledHypercube 2 n] (fun i ↦ 2 * cosineMap y i),
    eval (fun i ↦ 2 * cosineMap y i) P ≤ eval x P
  filter_upwards [hcomp.filter_mono inf_le_left, self_mem_nhdsWithin] with x hx hxS
  simpa only [hbase, periodicCosineLift, polyScale_eval, hinv x hxS] using hx

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
