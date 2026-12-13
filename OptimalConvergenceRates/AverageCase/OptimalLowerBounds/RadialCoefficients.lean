import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.OmittedSlots
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RescaledFamily
import Mathlib.Algebra.MvPolynomial.Expand

/-! Ordinary coefficient identities for a monomial multiplied by a radial power. -/

noncomputable section

open MvPolynomial Finset Finsupp
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan SphereBallTransfers

theorem sphereQuadratic_pow_coeff_odd {n : ℕ} (d : ℕ) {e : Fin n →₀ ℕ}
    (i : Fin n) (hi : ¬ 2 ∣ e i) : (sphereQuadratic n ^ d).coeff e = 0 := by
  have he : expand 2 ((∑ j : Fin n, X j : MvPolynomial (Fin n) ℝ)^d) = sphereQuadratic n ^ d := by
    simp [sphereQuadratic]
  rw [← he]
  exact coeff_expand_of_not_dvd _ hi

theorem sphereQuadratic_pow_coeff_axis {n : ℕ} (i : Fin n) (d : ℕ) :
    (sphereQuadratic n ^ d).coeff (single i (2*d)) = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    conv_lhs => arg 1; rhs; unfold sphereQuadratic
    rw [Finset.mul_sum, coeff_sum, Finset.sum_eq_single i]
    · have he : single i (2*(d+1)) = single i (2*d) + single i 2 :=
        by rw [← single_add]; congr 1
      rw [X_pow_eq_monomial, he, coeff_mul_monomial, mul_one]
      exact ih
    · intro j _ hj
      rw [X_pow_eq_monomial, coeff_mul_monomial']
      simp [single_le_iff, single_eq_of_ne hj, hj, Ne.symm hj]
    · simp

/-- Exponents in the pole, soft and normal blocks, without a degree restriction. -/
def blockPowers {h : ℕ} (T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) : Fin (4+h) →₀ ℕ :=
  equivFunOnFinite.symm (Fin.append (Fin.cons T u) v)

@[simp] theorem blockPowers_pole {h : ℕ} (T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) :
    blockPowers T u v ((0 : Fin 4).castAdd h) = T := by simp [blockPowers]

@[simp] theorem blockPowers_soft {h : ℕ} (T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) (i : Fin 3) :
    blockPowers T u v (i.succ.castAdd h) = u i := by simp [blockPowers]

@[simp] theorem blockPowers_normal {h : ℕ} (T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) (j : Fin h) :
    blockPowers T u v (Fin.natAdd 4 j) = v j := by simp [blockPowers]

theorem blockPowers_add {h : ℕ} (A B : ℕ) (u w : Fin 3 → ℕ) (v z : Fin h → ℕ) :
    blockPowers A u v + blockPowers B w z = blockPowers (A+B) (u+w) (v+z) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ by simp) i
  exact Fin.cases (by simp) (fun j ↦ by simp) j

theorem blockPowers_axis (h T : ℕ) :
    blockPowers T 0 (0 : Fin h → ℕ) = single ((0 : Fin 4).castAdd h) T := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · refine Fin.cases (by simp) (fun l ↦ ?_) j
    have hl : l.succ.castAdd h ≠ (0 : Fin 4).castAdd h := by
      intro he
      have H := congrArg Fin.val he
      change l.val + 1 = 0 at H
      omega
    simp [Finsupp.single_eq_of_ne hl]
  · simp [single_apply, Fin.ext_iff]

def blockMonomial {h : ℕ} (T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) : MvPolynomial (Fin (4+h)) ℝ :=
  MvPolynomial.monomial (blockPowers T u v) 1

theorem radial_block_diagonal {h : ℕ} (d T : ℕ) (u : Fin 3 → ℕ) (v : Fin h → ℕ) :
    (sphereQuadratic (4+h)^d * blockMonomial T u v).coeff (blockPowers (2*d+T) u v) = 1 := by
  have he := blockPowers_add (2*d) T 0 u 0 v
  rw [zero_add, zero_add, blockPowers_axis] at he
  rw [← he, blockMonomial, coeff_mul_monomial, sphereQuadratic_pow_coeff_axis, mul_one]

/-- A contributing monomial must have smaller exponents in every coordinate,
with every difference even. -/
theorem radial_block_support {h : ℕ} (d T S : ℕ) (u w : Fin 3 → ℕ) (v z : Fin h → ℕ)
    (hn : (sphereQuadratic (4+h)^d * blockMonomial T u v).coeff (blockPowers S w z) ≠ 0) :
    (∀ i, u i ≤ w i ∧ 2 ∣ w i-u i) ∧ (∀ j, v j ≤ z j ∧ 2 ∣ z j-v j) := by
  rw [blockMonomial, coeff_mul_monomial'] at hn
  split_ifs at hn with hle
  · rw [mul_one] at hn
    have H (i : Fin (4+h)) : blockPowers T u v i ≤ blockPowers S w z i ∧
        2 ∣ blockPowers S w z i - blockPowers T u v i := by
      refine ⟨hle i, ?_⟩
      by_contra hh
      exact hn (sphereQuadratic_pow_coeff_odd d i (by simpa using hh))
    exact ⟨fun i ↦ by simpa using H (i.succ.castAdd h), fun j ↦ by simpa using H (Fin.natAdd 4 j)⟩
  · contradiction

theorem monomialFinsupp_motion {h D : ℕ} (hD : 4 ≤ D) (m : Motion h) :
    monomialFinsupp (m.index hD) =
      blockPowers (D-((∑ i, m.soft i) + ∑ j, m.normal j)) m.soft m.normal := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Fin.cases (by simp [Motion.index, tangentIndex]) (fun i ↦ by simp [Motion.index, tangentIndex]) j
  · simp [Motion.index, tangentIndex]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
