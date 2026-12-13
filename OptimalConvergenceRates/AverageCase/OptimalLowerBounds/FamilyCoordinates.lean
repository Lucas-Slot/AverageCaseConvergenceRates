import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientCalculus
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.BoxVolume
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.DeterministicGap

/-! Compact coefficient control and the hierarchy obstruction on the actual
anisotropic box of perturbations. -/

noncomputable section

open MvPolynomial Finset Set
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan SphereBallTransfers QuarticConvergence

theorem smooth_rescaledFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h d : ℕ) (c : ℝ) {r : E → ℝ} (hr : ContDiff ℝ 1 r) :
    CoeffSmooth (fun z ↦ rescaledFamily h d c (r z)) := by
  let f (i : Fin 4) (z : E) := profileVars h (r z) i
  have hf (i : Fin 4) : CoeffSmooth (f i) := by
    dsimp [f, profileVars]
    split_ifs
    · exact (CoeffSmooth.scalar hr).mul (CoeffSmooth.const _)
    · exact CoeffSmooth.const _
  have hq := CoeffSmooth.substitute (positiveQuartic c) f hf
  exact ((CoeffSmooth.const _).mul hq).add (CoeffSmooth.const _)

theorem rescaledFamily_coordinates_bounded (h d : ℕ) (c : ℝ) :
    ∃ B : ℝ, ∀ r ∈ Icc (0:ℝ) 1, ‖Form.ofPolynomial (2*d) (rescaledFamily h d c r)‖ ≤ B := by
  have hcont := ((smooth_rescaledFamily h d c contDiff_id).toForm (2*d)).continuous.norm
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image hcont).bddAbove
  exact ⟨B, fun r hr ↦ hB (mem_image_of_mem _ hr)⟩

/-- One fixed relative width works for all large orders and every retained
coefficient vector, with no shrinking in the other parameter directions. -/
theorem exists_gap_on_retainedBox {h d : ℕ} (hd : 2 ≤ d) :
    ∃ c η b a : ℝ, 0 < c ∧ 0 < η ∧ 0 < b ∧ b ≤ 1 ∧ 0 < a ∧
      ∃ s₀ : ℕ, ∀ s ≥ s₀, let r := b / ((s:ℝ)+1)
      ∀ u ∈ retainedBox h (2*d) η r, a / ((s:ℝ)+1)^4 ≤
        sphereSOSError (rescaledFamily h d c r + (extendRetained u).toMvPolynomial) s := by
  obtain ⟨c, ε, b, a, hc, hε, hb, hb1, ha, j, hj⟩ := exists_rescaledFamily_gap (h := h) hd
  let N := (Fintype.card (MonomialIndex (4+h) (2*d)) : ℝ)
  let η := ε/(N+1)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hη : 0 < η := div_pos hε (by linarith)
  refine ⟨c, η, b, a, hc, hη, hb, hb1, ha, j, ?_⟩
  intro s hs r u hu
  have hr : 0 < r := by dsimp [r]; positivity
  apply hj s hs _ (Form.toMvPolynomial_isHomogeneous _)
  intro x hx
  have hh := coefficientBox_weight hη.le hr.le (extendRetained_mem_box hu) x hx
  have hW : 0 ≤ perturbationWeight r x := by unfold perturbationWeight normalSq; positivity
  apply hh.trans (mul_le_mul_of_nonneg_right _ hW)
  change N*η ≤ ε
  have := div_mul_cancel₀ ε (by linarith : N+1 ≠ 0)
  change η*(N+1) = ε at this
  nlinarith

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
