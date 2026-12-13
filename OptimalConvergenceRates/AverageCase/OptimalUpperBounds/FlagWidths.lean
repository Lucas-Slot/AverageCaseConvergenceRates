import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSampling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagFrameConditioning

/-! The concrete translation and tilt rectangles satisfy the differential transport weights. -/

noncomputable section

open Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem flag_translation_widths {h : ℕ} {r a : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (ha : 0 < a) (ha₁ : a ≤ 1) (i : FlagAxis h) :
    r ≤ axisWeight r a i ∧ 0 ≤ translationWidth r a i ∧ translationWidth r a i ≤ r ∧
      axisWeight r a i * translationWidth r a i ≤ r^2 := by
  rcases i with _ | (_ | _) <;> simp only [axisWeight, translationWidth]
  · exact ⟨le_rfl,hr,le_rfl,by rw [sq]⟩
  · exact ⟨hra, by positivity, (div_le_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_left hra hr]),
      by rw [mul_div_cancel₀ _ ha.ne']⟩
  · exact ⟨hra.trans ha₁, sq_nonneg _, by nlinarith [mul_nonneg hr (sub_nonneg.mpr (hra.trans ha₁))],
      by simp⟩

theorem flag_column_widths {h : ℕ} {r a : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (ha : 0 < a) (ha₁ : a ≤ 1) (j i : FlagAxis h) :
    0 ≤ columnWidth r a j i ∧ columnWidth r a j i ≤ 1 ∧
      axisWeight r a i * columnWidth r a j i ≤ axisWeight r a j := by
  have hr₁ := hra.trans ha₁
  rcases j with _ | (_ | _) <;> rcases i with _ | (_ | _) <;>
    simp [columnWidth, axisWeight, hr, hra, hr₁, ha₁, ha.le, div_le_one₀ ha, ha.ne']
  all_goals first | positivity | (field_simp; simp [hr]) | assumption

/-- Adding the sampled perturbation to half the identity keeps every column
inside the weight bounds, including the free upper off-diagonal blocks. -/
theorem shifted_matrix_weights {h : ℕ} {r a c : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hc : 0 ≤ c) (hc₁ : c ≤ 1/2)
    (D : Matrix (FlagAxis h) (FlagAxis h) ℝ)
    (hD : ∀ i j, |D i j| ≤ c * columnWidth r a j i) :
    let K (i j : FlagAxis h) := (if i = j then 1/2 else 0) + D i j
    (∀ i j, |K i j| ≤ 1) ∧ (∀ i j, axisWeight r a i * |K i j| ≤ axisWeight r a j) := by
  classical
  intro K
  have hD₁ (i j) : |D i j| ≤ c :=
    (hD i j).trans (mul_le_of_le_one_right hc (flag_column_widths hr hra ha ha₁ j i).2.1)
  have hK (i j) : |K i j| ≤ 1 := by
    apply (abs_add_le ..).trans
    split_ifs
    · norm_num
      linarith [hD₁ i j]
    · simp
      linarith [hD₁ i j]
  refine ⟨hK,?_⟩
  intro i j
  have hw := hr.trans (flag_translation_widths hr hra ha ha₁ i).1
  by_cases h : i = j
  · subst j
    exact mul_le_of_le_one_right hw (hK i i)
  · have H := flag_column_widths hr hra ha ha₁ j i
    have H' := (hD i j).trans (mul_le_of_le_one_left H.1 (by linarith : c ≤ 1))
    simpa [K,h] using (mul_le_mul_of_nonneg_left H' hw).trans H.2.2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
