import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Transport of the enlarged derivative boxes to nearby, possibly nonorthogonal frames. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem abs_finite_sum_bound {I : Type*} [Fintype I] (v : I → ℝ) (C : ℝ)
    (h : ∀ i, |v i| ≤ C) : |∑ i, v i| ≤ (Fintype.card I : ℝ) * C := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ h i)

private theorem shrink_product_three {a b c d B : ℝ} (ha : 0 ≤ a*b) (hc : 0 ≤ c)
    (hc' : c ≤ 1) (hd : d ≤ 1) (hab : a*b ≤ B) : a*b*c*d ≤ B :=
  ((mul_le_of_le_one_right (mul_nonneg ha hc) hd).trans
    (mul_le_of_le_one_right ha hc')).trans hab

/-- After translation, a tilt can be sampled using an ordinary matrix. Column
`j` permits contamination of row `i` of size at most `min 1 (w j / w i)`.
The flag with weights `r,a,1` therefore costs exactly its three lower off-diagonal blocks. -/
theorem weighted_frame_transport {I : Type*} [Fintype I] (w : I → ℝ)
    (K : I → I → ℝ) {r A : ℝ} (hw : ∀ i, 0 ≤ w i) (hA : 0 ≤ A)
    (hK : ∀ i j, |K i j| ≤ 1) (hKw : ∀ i j, w i * |K i j| ≤ w j)
    (g : I → ℝ) (H : I → I → ℝ) (T : I → I → I → ℝ)
    (hg : ∀ i, |g i| ≤ A * r^2 * w i)
    (hH : ∀ i j, |H i j| ≤ A * w i * w j)
    (hT : ∀ i j k, |T i j k| ≤ A * (w i + w j + w k)) :
    (∀ p, |∑ i, g i * K i p| ≤ (Fintype.card I : ℝ) * (A * r^2 * w p)) ∧
    (∀ p q, |∑ i, ∑ j, H i j * K i p * K j q| ≤
      (Fintype.card I : ℝ)^2 * (A * w p * w q)) ∧
    (∀ p q s, |∑ i, ∑ j, ∑ k, T i j k * K i p * K j q * K k s| ≤
      (Fintype.card I : ℝ)^3 * (A * (w p + w q + w s))) := by
  have hn : 0 ≤ (Fintype.card I : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro p
    apply abs_finite_sum_bound
    intro i
    rw [abs_mul]
    calc _ ≤ A*r^2*w i * |K i p| := by gcongr; exact hg i
         _ ≤ _ := by rw [mul_assoc]; gcongr; exact hKw i p
  · intro p q
    rw [sq, mul_assoc]
    apply abs_finite_sum_bound
    intro i
    apply abs_finite_sum_bound
    intro j
    simp only [abs_mul]
    calc _ ≤ A*w i*w j * |K i p| * |K j q| := by gcongr; exact hH i j
         _ = A*(w i * |K i p|)*(w j * |K j q|) := by ring
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hKw i p) hA) (hKw j q)
           (mul_nonneg (hw j) (abs_nonneg _)) (mul_nonneg hA (hw p))
  · intro p q s
    rw [pow_succ, sq, mul_assoc, mul_assoc]
    apply abs_finite_sum_bound
    intro i
    apply abs_finite_sum_bound
    intro j
    apply abs_finite_sum_bound
    intro k
    simp only [abs_mul]
    let a := |K i p|
    let b := |K j q|
    let c := |K k s|
    have hp : w i*a*b*c ≤ w p :=
      shrink_product_three (mul_nonneg (hw _) (abs_nonneg _)) (abs_nonneg _) (hK j q) (hK k s) (hKw i p)
    have hq : w j*b*a*c ≤ w q :=
      shrink_product_three (mul_nonneg (hw _) (abs_nonneg _)) (abs_nonneg _) (hK i p) (hK k s) (hKw j q)
    have hs : w k*c*a*b ≤ w s :=
      shrink_product_three (mul_nonneg (hw _) (abs_nonneg _)) (abs_nonneg _) (hK i p) (hK j q) (hKw k s)
    change |T i j k| * a*b*c ≤ _
    calc _ ≤ A*(w i + w j + w k)*a*b*c := by
           gcongr <;> first | exact hT i j k | exact abs_nonneg _
         _ = A*(w i*a*b*c + w j*b*a*c + w k*c*a*b) := by ring
         _ ≤ _ := by gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
