import OptimalConvergenceRates.AverageCase.Kostlan.ProjectivePartialCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.List.OfFn

/-! Classical derivative tensors in the ordinary coordinate system of the projective jet law. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.Kostlan

private theorem mixedPartial_append {n : ℕ} (u v : List (Fin n)) (f : (Fin n → ℝ) → ℝ) :
    mixedPartial (u++v) f = mixedPartial v (mixedPartial u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons i u ih => exact ih (coordinatePartial i f)

/-- Ordered coordinate differentiation agrees with evaluation of the usual symmetric
derivative tensor. The reverse order matches the recursive convention for mixed partials. -/
theorem tensor_coordinate_partial {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (k : ℕ) (i : Fin k → Fin n) (x : Fin n → ℝ) :
    mixedPartial (List.ofFn i).reverse f x =
      iteratedFDeriv ℝ k f x (fun j ↦ Pi.single (i j) 1) := by
  induction k generalizing x with
  | zero => simp [mixedPartial]
  | succ k ih =>
    rw [List.ofFn_succ,List.reverse_cons,mixedPartial_append]
    change fderiv ℝ (mixedPartial (List.ofFn (fun j ↦ i j.succ)).reverse f) x (Pi.single (i 0) 1) = _
    rw [funext (ih (fun j ↦ i j.succ))]
    have h := (hf.contDiffAt (x := x)).differentiableAt_iteratedFDeriv (m := k) (by simp)
    exact (h.iteratedFDeriv_succ_apply_left' (m := fun j ↦ Pi.single (i j) 1)).symm

/-- Each component used in a flag witness is the derivative tensor evaluated on
the actual frame columns. -/
theorem tensor_affine_coordinates {n k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : Fin n → ℝ) (U : ChartFrame n) (i : Fin k → Fin n) :
    mixedPartial (List.ofFn i).reverse (fun w ↦ f (x + U w)) 0 =
      iteratedFDeriv ℝ k f x (fun j ↦ U (Pi.single (i j) 1)) := by
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let g (y : Fin n → ℝ) := f (x+y)
  have hg : ContDiff ℝ ⊤ g := hf.comp (contDiff_const.add contDiff_id)
  have hcomp := tensor_coordinate_partial (hg.comp L.contDiff) k i 0
  change mixedPartial _ (g ∘ L) 0 = _
  rw [hcomp,L.iteratedFDeriv_comp_right hg 0 (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [map_zero, g, iteratedFDeriv_comp_add_left,add_zero]
  rfl

end OptimalConvergenceRates.AverageCase.Kostlan
