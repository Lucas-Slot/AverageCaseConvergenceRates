import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedQuarticRotation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledJetTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampleDomainBounds

/-! The five changes of soft axes preserve the weights of the sampled
gradient, Hessian and cubic. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def flagRotationEntry {h : ℕ} (T : ChartFrame 2) : FlagAxis h → FlagAxis h → ℝ
  | .inl i, .inl j => T (Pi.single j 1) i
  | .inr i, .inr j => (Pi.single j (1 : ℝ) : HardFlagAxis h → ℝ) i
  | _, _ => 0

private theorem softFlagRotation_entry {h : ℕ} (T : ChartFrame 2) (i j : FlagAxis h) :
    softFlagRotation h T (Pi.single (flagAxisEquiv h j) 1) (flagAxisEquiv h i) =
      flagRotationEntry T i j := by
  rw [← reindex_single]
  cases j with
  | inl j =>
    have he : (Pi.single (.inl j) (1 : ℝ) : FlagAxis h → ℝ) = Sum.elim (Pi.single j 1) 0 := by
      ext k
      cases k <;> simp [Pi.single_apply]
    rw [he, softFlagRotation_sum]
    change Sum.elim _ _ ((flagAxisEquiv h).symm (flagAxisEquiv h i)) = _
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl
  | inr j =>
    have he : (Pi.single (.inr j) (1 : ℝ) : FlagAxis h → ℝ) =
        Sum.elim (0 : Fin 2 → ℝ) (Pi.single j (1 : ℝ) : HardFlagAxis h → ℝ) := by
      ext k
      cases k <;> simp [Pi.single_apply]
    rw [he, softFlagRotation_sum, map_zero]
    change Sum.elim _ _ ((flagAxisEquiv h).symm (flagAxisEquiv h i)) = _
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl

theorem quartic_rotation_weight_bounds (h : ℕ) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (b : Fin 5) (i j : Fin (3+h)) :
    let k := softFlagRotation h (quarticTestRotation b) (Pi.single j 1) i
    |k| ≤ 1 ∧ chartAxisWeight r a i * |k| ≤ chartAxisWeight r a j := by
  obtain ⟨i, rfl⟩ := (flagAxisEquiv h).surjective i
  obtain ⟨j, rfl⟩ := (flagAxisEquiv h).surjective j
  dsimp only
  rw [softFlagRotation_entry, flagAxis_weight_reindex, flagAxis_weight_reindex]
  have hw (u : FlagAxis h) : 0 ≤ axisWeight r a u := by
    rcases u with _ | (_ | _) <;> first | exact hr | exact ha | exact zero_le_one
  rcases i with i | i <;> rcases j with j | j
  · have hb : |quarticTestRotation b (Pi.single j 1) i| ≤ 1 := by
      fin_cases b <;> fin_cases i <;> fin_cases j <;> norm_num [quarticTestRotation, quarticTestAxis, Pi.single_apply]
    exact ⟨hb, mul_le_of_le_one_right hr hb⟩
  · simp [flagRotationEntry, hw]
  · simp [flagRotationEntry, hw]
  · by_cases he : j = i
    · subst j
      simp [flagRotationEntry]
    · simp [flagRotationEntry, Pi.single_apply, he, hw]

/-- Every restricted Taylor coefficient in the rotated sampled frame has its
original flag width. The loss is uniform in the rotation and in the two radii. -/
theorem quartic_rotated_slots_of_tensors {h d : ℕ} (hd : 3 ≤ 2*d)
    (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    {r a D : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hD : 0 ≤ D)
    (i : Fin 5) :
    let f (z : Fin (3+h) → ℝ) := affineProjectiveValue F (p + U z)
    let w := chartAxisWeight (h := h) r a
    (∀ i, |tensorComponent f (firstAxis i) 0| ≤ D*r^2*w i) →
    (∀ i j, |tensorComponent f (secondAxes i j) 0| ≤ D*w i*w j) →
    (∀ i j k, |tensorComponent f (thirdAxes i j k) 0| ≤ D*(w i+w j+w k)) →
    ∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p ((softFlagRotation h (quarticTestRotation i)).trans U)
      F (derivativeSlotEmbedding hd s)| ≤ (3 * ((3+h : ℕ) : ℝ)^3 * D) * jetWidth r a (slotKind s) := by
  intro f w hg hH hT s
  let T := softFlagRotation h (quarticTestRotation i)
  let K (k j : Fin (3+h)) := T (Pi.single j 1) k
  have hw (k : Fin (3+h)) : 0 ≤ w k := by
    obtain ⟨k, rfl⟩ := (flagAxisEquiv h).surjective k
    dsimp only [w]
    rw [flagAxis_weight_reindex]
    rcases k with _ | (_ | _) <;> first | exact hr | exact hr.trans hra | exact zero_le_one
  have hK := quartic_rotation_weight_bounds h hr (hr.trans hra) i
  obtain ⟨b₁, b₂, b₃⟩ := weighted_frame_transport w K hw hD (fun i j ↦ (hK i j).1)
    (fun i j ↦ (hK i j).2) _ _ _ hg hH hT
  obtain ⟨e₁, e₂, e₃⟩ := tensor_frame_expansions f 0 K
  simp only [Fintype.card_fin] at b₁ b₂ b₃
  let n : ℝ := ((3+h : ℕ) : ℝ)
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ 3+h by omega)
  have hn₁ : n ≤ n^3 := by simpa using pow_le_pow_right₀ hn (show 1 ≤ 3 by decide)
  have hn₂ : n^2 ≤ n^3 := pow_le_pow_right₀ hn (by decide)
  have h := sampled_jet_of_tensors hd F p 0 U T hr hra (C := n^3*D) (by positivity)
  have hh := h (fun j ↦ ?_) (fun j k ↦ ?_) (fun j k l ↦ ?_) s
  · simpa only [map_zero, add_zero, n, ← mul_assoc] using hh
  · rw [e₁ j]
    have hbound := mul_le_mul_of_nonneg_right hn₁ (mul_nonneg (mul_nonneg hD (sq_nonneg r)) (hw j))
    exact (b₁ j).trans (by simpa only [mul_assoc] using hbound)
  · rw [e₂ j k]
    have hbound := mul_le_mul_of_nonneg_right hn₂ (mul_nonneg (mul_nonneg hD (hw j)) (hw k))
    exact (b₂ j k).trans (by simpa only [mul_assoc] using hbound)
  · rw [e₃ j k l]
    exact (b₃ j k l).trans_eq (mul_assoc (n^3) D _).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
