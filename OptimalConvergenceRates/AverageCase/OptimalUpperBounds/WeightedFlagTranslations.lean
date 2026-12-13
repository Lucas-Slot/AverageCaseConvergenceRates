import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WeightedFlagFrames

/-! Taylor transport for the translations of nested flag witnesses. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem finite_sum_upper {I : Type*} [Fintype I] (v : I → ℝ) (C : ℝ)
    (h : ∀ i, v i ≤ C) : ∑ i, v i ≤ (Fintype.card I : ℝ)*C := by
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ h i)

/-- The displacement has size at most `r` and weighted size at most `r²`. For
the three weights `r,a,1` these are the point widths `r,r²/a,r²`. -/
theorem weighted_flag_translation {I : Type*} [Fintype I] {r A : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (w δ : I → ℝ) (hw : ∀ i, r ≤ w i)
    (hd : ∀ i, |δ i| ≤ r) (hwd : ∀ i, w i * |δ i| ≤ r^2)
    (g g' : I → ℝ) (H H' : I → I → ℝ) (T T' : I → I → I → ℝ)
    (hg : ∀ i, |g i| ≤ A*r^3) (hH : ∀ i j, |H i j| ≤ A*w i*w j)
    (hT : ∀ i j k, |T i j k| ≤ A*(w i+w j+w k))
    (h1 : ∀ i, |g' i| ≤ |g i| + (∑ j, |H i j| * |δ j|) +
      (∑ j, ∑ k, |T i j k| * |δ j| * |δ k|) + A*r^3)
    (h2 : ∀ i j, |H' i j| ≤ |H i j| + (∑ k, |T i j k| * |δ k|) + A*r^2)
    (h3 : ∀ i j k, |T' i j k| ≤ |T i j k| + A*r) :
    let n : ℝ := Fintype.card I
    (∀ i, |g' i| ≤ A*(2+n+3*n^2)*r^2*w i) ∧
    (∀ i j, |H' i j| ≤ A*(2+3*n)*w i*w j) ∧
    (∀ i j k, |T' i j k| ≤ 2*A*(w i+w j+w k)) := by
  intro n
  have hw₀ (i) := hr.trans (hw i)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlin (i j) : |H i j| * |δ j| ≤ A*r^2*w i := by
    calc _ ≤ A*w i*w j * |δ j| := mul_le_mul_of_nonneg_right (hH i j) (abs_nonneg _)
         _ = A*w i*(w j * |δ j|) := by ring
         _ ≤ A*w i*r^2 := mul_le_mul_of_nonneg_left (hwd j) (mul_nonneg hA (hw₀ i))
         _ = _ := by ring
  have hquad (i j k) : |T i j k| * |δ j| * |δ k| ≤ 3*A*r^2*w i := by
    have H₁ : w i * |δ j| * |δ k| ≤ w i*r*r
      := mul_le_mul (mul_le_mul_of_nonneg_left (hd j) (hw₀ i)) (hd k) (abs_nonneg _) (mul_nonneg (hw₀ i) hr)
    have H₂ : w j * |δ j| * |δ k| ≤ r^2*w i := by
      exact mul_le_mul (hwd j) ((hd k).trans (hw i)) (abs_nonneg _) (sq_nonneg _)
    have H₃ : w k * |δ k| * |δ j| ≤ r^2*w i :=
      mul_le_mul (hwd k) ((hd j).trans (hw i)) (abs_nonneg _) (sq_nonneg _)
    calc _ ≤ A*(w i+w j+w k) * |δ j| * |δ k| := by gcongr; exact hT i j k
         _ = A*(w i * |δ j| * |δ k| + w j * |δ j| * |δ k| + w k * |δ k| * |δ j|) := by ring
         _ ≤ A*(w i*r*r + r^2*w i + r^2*w i) :=
           mul_le_mul_of_nonneg_left (add_le_add (add_le_add H₁ H₂) H₃) hA
         _ = _ := by ring
  have hcub (i j k) : |T i j k| * |δ k| ≤ 3*A*w i*w j := by
    have hi : w i * |δ k| ≤ w i*w j := mul_le_mul_of_nonneg_left ((hd k).trans (hw j)) (hw₀ i)
    have hj : w j * |δ k| ≤ w j*w i := mul_le_mul_of_nonneg_left ((hd k).trans (hw i)) (hw₀ j)
    have hrr : r*r ≤ w i*w j := mul_le_mul (hw i) (hw j) hr (hw₀ i)
    calc _ ≤ A*(w i+w j+w k) * |δ k| := by gcongr; exact hT i j k
         _ = A*(w i * |δ k| + w j * |δ k| + w k * |δ k|) := by ring
         _ ≤ A*(w i*w j + w j*w i + w i*w j) :=
           mul_le_mul_of_nonneg_left (add_le_add (add_le_add hi hj) ((hwd k).trans (by nlinarith))) hA
         _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hbase : A*r^3 ≤ A*r^2*w i := by
      rw [pow_succ r 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw i) (by positivity)
    have hx : ∑ j, ∑ k, |T i j k| * |δ j| * |δ k| ≤ n*(n*(3*A*r^2*w i)) :=
      finite_sum_upper _ _ fun j ↦ finite_sum_upper _ _ (hquad i j)
    have hy : ∑ j, |H i j| * |δ j| ≤ n*(A*r^2*w i) := finite_sum_upper _ _ (hlin i)
    exact (h1 i).trans (by linarith [hg i])
  · intro i j
    have hx : ∑ k, |T i j k| * |δ k| ≤ n*(3*A*w i*w j) := finite_sum_upper _ _ (hcub i j)
    have hy : A*r^2 ≤ A*(w i*w j) :=
      mul_le_mul_of_nonneg_left (by simpa [sq] using mul_le_mul (hw i) (hw j) hr (hw₀ i)) hA
    exact (h2 i j).trans (by linarith [hH i j])
  · intro i j k
    have hy : A*r ≤ A*(w i+w j+w k) :=
      mul_le_mul_of_nonneg_left (by linarith [hw i, hw₀ j, hw₀ k]) hA
    exact (h3 i j k).trans (by linarith [hT i j k])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
