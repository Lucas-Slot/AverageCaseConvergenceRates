import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-! Quantitative finite linear division from a lower determinant bound
and a uniform bound on the matrix entries. -/

noncomputable section
open Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem abs_det_bounded {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (Fintype.card (Equiv.Perm (Fin n)):ℝ)*K^n := by
  rw [Matrix.det_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _σ : Equiv.Perm (Fin n), K^n := by
         apply sum_le_sum
         intro σ _
         have H := prod_le_prod₀ (s := univ) (fun i _ ↦ abs_nonneg (A (σ i) i)) (fun i _ ↦ h (σ i) i)
         rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
           simpa [hs,Finset.abs_prod] using H
       _ = _ := by simp

theorem bounded_cramer_solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {K d : ℝ}
    (hK : 1 ≤ K) (hA : ∀ i j, |A i j| ≤ K) (hd : 0 < d) (hdet : d ≤ |A.det|)
    (v : Fin n → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    ∃ w : Fin n → ℝ, A *ᵥ w = v ∧ ∀ i, |w i| ≤ ((Fintype.card (Equiv.Perm (Fin n)):ℝ)*K^n)/d := by
  let w := A.det⁻¹ • A.cramer v
  have hn := hd.trans_le hdet
  have hne := abs_pos.mp hn
  refine ⟨w,?_,?_⟩
  · rw [show A *ᵥ w = A.det⁻¹ • (A *ᵥ A.cramer v) from Matrix.mulVec_smul ..,A.mulVec_cramer,smul_smul,inv_mul_cancel₀ hne,one_smul]
  · intro j
    have H := abs_det_bounded (A.updateCol j v) (zero_le_one.trans hK) (fun i k ↦ by
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact (hv i).trans hK
      · exact hA i k)
    change |A.det⁻¹*(A.cramer v j)| ≤ _
    rw [abs_mul,abs_inv,Matrix.cramer_apply,mul_comm,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right H hn.le).trans (div_le_div_of_nonneg_left (by positivity) hd hdet)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
