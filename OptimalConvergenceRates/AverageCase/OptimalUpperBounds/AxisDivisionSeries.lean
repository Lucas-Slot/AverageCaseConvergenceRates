import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic

/-! Division of a convergent multivariate analytic expansion by one coordinate.
A finite telescoping identity removes that coordinate from each homogeneous term. -/

noncomputable section

open Finset
open scoped ENNReal NNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def zeroFiber (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E × ℂ) →L[ℂ] E × ℂ := (ContinuousLinearMap.fst ℂ E ℂ).prod 0

private def mixedArgument {n : ℕ} (i : Fin (n+1)) (j : Fin n) : (E × ℂ) →L[ℂ] E × ℂ :=
  if i.succAbove j < i then ContinuousLinearMap.id ℂ _ else zeroFiber E

def axisDivisionSeries (p : FormalMultilinearSeries ℂ (E × ℂ) ℂ) :
    FormalMultilinearSeries ℂ (E × ℂ) ℂ :=
  fun n ↦ ∑ i : Fin (n+1), (((p (n+1)).curryMid i) (0,1)).compContinuousLinearMap (mixedArgument i)

theorem zeroFiber_norm_le : ‖zeroFiber E‖ ≤ 1 := by
  apply (zeroFiber E).opNorm_le_bound zero_le_one
  intro x
  change ‖(x.1, (0 : ℂ))‖ ≤ 1 * ‖x‖
  simpa [Prod.norm_def] using (le_max_left ‖x.1‖ ‖x.2‖)

theorem axisDivisionSeries_norm (p : FormalMultilinearSeries ℂ (E × ℂ) ℂ) (n : ℕ) :
    ‖axisDivisionSeries p n‖ ≤ (n+1 : ℝ) * ‖p (n+1)‖ := by
  apply (norm_sum_le ..).trans
  have hm (i : Fin (n+1)) (j : Fin n) : ‖mixedArgument (E := E) i j‖ ≤ 1 := by
    unfold mixedArgument
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · exact zeroFiber_norm_le
  have ht (i : Fin (n+1)) :
      ‖(((p (n+1)).curryMid i) ((0 : E), (1 : ℂ))).compContinuousLinearMap (mixedArgument i)‖ ≤
        ‖p (n+1)‖ := by
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    have hprod : ∏ j, ‖mixedArgument (E := E) i j‖ ≤ 1 :=
      prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hm i j)
    apply (mul_le_of_le_one_right (norm_nonneg _) hprod).trans
    simpa [Prod.norm_def] using ((p (n+1)).curryMid i).le_opNorm ((0 : E), (1 : ℂ))
  simpa using sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun i _ ↦ ht i)

theorem axisDivisionSeries_diag (p : FormalMultilinearSeries ℂ (E × ℂ) ℂ) (n : ℕ) (x : E × ℂ) :
    x.2 * axisDivisionSeries p n (fun _ ↦ x) =
      p (n+1) (fun _ ↦ x) - p (n+1) (fun _ ↦ zeroFiber E x) := by
  classical
  let f := p (n+1)
  have he := f.toMultilinearMap.map_sub_map_piecewise (fun _ ↦ x) (fun _ ↦ zeroFiber E x) univ
  simp only [Finset.piecewise_univ, mem_univ, true_implies] at he
  rw [show p (n+1) (fun _ ↦ x) - p (n+1) (fun _ ↦ zeroFiber E x) = _ from he]
  simp only [axisDivisionSeries, ContinuousMultilinearMap.sum_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  let m (j : Fin n) := mixedArgument i j x
  change x.2 * (f.curryMid i (0,1) m) = _
  rw [← smul_eq_mul, ← ContinuousMultilinearMap.smul_apply, ← map_smul]
  change f (i.insertNth (x.2 • ((0 : E), (1 : ℂ))) m) = f _
  congr 1
  funext j
  cases j using Fin.succAboveCases i with
  | x =>
    simp [zeroFiber, Prod.ext_iff]
  | p j =>
    simp [m, mixedArgument, Fin.ne_succAbove, apply_ite] <;> split_ifs <;> rfl

theorem axisDivisionSeries_radius_pos (p : FormalMultilinearSeries ℂ (E × ℂ) ℂ)
    (hp : 0 < p.radius) : 0 < (axisDivisionSeries p).radius := by
  obtain ⟨C, R, hC, hR, h⟩ := p.le_mul_pow_of_radius_pos hp
  let ρ : ℝ≥0 := ⟨(2*R)⁻¹, by positivity⟩
  have hρ : 0 < ρ := by change 0 < (2*R)⁻¹; positivity
  apply (ENNReal.coe_pos.mpr hρ).trans_le
  apply (axisDivisionSeries p).le_radius_of_bound (C*R) (r := ρ)
  intro n
  have hnat : (n+1 : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
  have hpow : 0 < (2*R)^n := by positivity
  change ‖axisDivisionSeries p n‖ * ((2*R)⁻¹)^n ≤ _
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpow]
  apply (axisDivisionSeries_norm p n).trans
  apply (mul_le_mul hnat (h (n+1)) (norm_nonneg _) (by positivity)).trans_eq
  rw [pow_succ, mul_pow]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
