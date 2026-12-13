import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RobustObstruction

/-! Lower bound for every polynomial in the perturbation family at the inverse-order radius. -/

noncomputable section

open MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers QuarticConvergence

theorem exists_rescaledFamily_gap {h d : ℕ} (hd : 2 ≤ d) :
    ∃ c ε b a : ℝ, 0 < c ∧ 0 < ε ∧ 0 < b ∧ b ≤ 1 ∧ 0 < a ∧
      ∃ s₀ : ℕ, ∀ s ≥ s₀, let r := b / ((s : ℝ) + 1)
      ∀ A : MvPolynomial (Fin (4+h)) ℝ, A.IsHomogeneous (2*d) →
        (∀ x ∈ sphereSet (4+h), |eval x A| ≤ ε * perturbationWeight r x) →
        a / ((s:ℝ) + 1)^4 ≤ sphereSOSError (rescaledFamily h d c r + A) s := by
  obtain ⟨c, ε, b, hc, hε, hεc, hb, hb1, hno⟩ := exists_robust_obstruction
  obtain ⟨j, hj⟩ := rescaledFamily_gap_of_no_roots (h := h) hd
  refine ⟨c, ε, b, min c 1 / 6 * b^4, hc, hε, hb, hb1, by positivity, max 2 j, ?_⟩
  intro s hs r A hA hpert
  have hs0 : 0 ≤ (s:ℝ) := by positivity
  have hr : 0 < r := div_pos hb (by positivity)
  have hrb : r ≤ b := (div_le_iff₀ (by positivity : 0 < (s:ℝ)+1)).mpr (by nlinarith)
  have hkr : (s:ℝ)*r ≤ b := by
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (s:ℝ)+1)]
    nlinarith
  have h := hj s (by omega) c r ε hc hr.le (hrb.trans hb1) hεc A hA hpert
    (hno (by omega) hr hrb hkr A hpert)
  simpa only [r, div_pow, mul_div_assoc] using h

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
