import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellThinPreparation

/-! Division of analytic factors by a small perturbation of a horizontal
monomial. For a quartic divisor the remainder has four transverse coefficients. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The quotient is uniformly bounded in Wiener norm. The cubic remainder
is the truncation of a series close to the given factor. -/
theorem horizontal_factor_wiener_division (n : ℕ) (E F : BidiskWiener) (hE : ‖E‖ ≤ 1/4) :
    ∃ Q G : BidiskWiener, ‖Q‖ ≤ 2*‖F‖ ∧ ‖G-F‖ ≤ 2*‖E‖*‖F‖ ∧
      wienerMul (seriesMonomial (n,0)+E) Q + wienerRemainder (n,0) G = F := by
  let B := wienerBackward (n,0)
  let D := B.comp (wienerMul E)
  have hB : ‖B‖ ≤ 1 := wienerBackward_norm _
  have hD : ‖D‖ ≤ ‖E‖ := (B.opNorm_comp_le _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hB).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (wienerMul_bound E)))
  obtain ⟨J,hJ,hsol⟩ := small_operator_inverse D (hD.trans (by linarith))
  let Q := J (B F)
  let G := F-wienerMul E Q
  have hQ : ‖Q‖ ≤ 2*‖F‖ := (J.le_opNorm _).trans (mul_le_mul hJ
    ((B.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hB)) (norm_nonneg _) (by norm_num))
  have hback : B G = Q := by
    have H : Q+B (wienerMul E Q) = B F := hsol (B F)
    simpa only [G,map_sub] using (eq_sub_of_add_eq H).symm
  refine ⟨Q,G,hQ,?_,?_⟩
  · rw [show G-F = -(wienerMul E Q) by dsimp [G]; abel, norm_neg]
    calc ‖wienerMul E Q‖ ≤ ‖E‖*‖Q‖ := wienerMul_bound E Q
         _ ≤ ‖E‖*(2*‖F‖) := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
         _ = _ := by ring
  · have H := wiener_monomial_division (n,0) G
    change wienerShift (n,0) (B G) + _ = G at H
    rw [hback] at H
    rw [map_add,ContinuousLinearMap.add_apply,wienerMul_monomial]
    change wienerShift (n,0) Q + wienerMul E Q + _ = F
    calc _ = (wienerShift (n,0) Q + wienerRemainder (n,0) G) + wienerMul E Q := by abel
         _ = F := by rw [H]; exact sub_add_cancel _ _

/-- On a thin transverse disk the remainder coefficients stay close to the
horizontal-axis coefficients of the uncompressed factor. -/
theorem thin_horizontal_factor_wiener_division (n : ℕ) (E F : BidiskWiener)
    (ρ : DiskCompression) (hE : ‖E‖ ≤ 1/4) :
    ∃ Q G : BidiskWiener, ‖Q‖ ≤ 2*‖F‖ ∧
      ‖G-wienerAxis true F‖ ≤ (2*‖E‖+(ρ:ℝ))*‖F‖ ∧
      wienerMul (seriesMonomial (n,0)+E) Q + wienerRemainder (n,0) G = wienerThin true ρ F := by
  let T := wienerThin true ρ F
  have hT : ‖T‖ ≤ ‖F‖ := ((wienerThin true ρ).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerThin_norm ..))
  obtain ⟨Q,G,hQ,hG,h⟩ := horizontal_factor_wiener_division n E T hE
  refine ⟨Q,G,hQ.trans (by linarith),?_,h⟩
  calc ‖G-wienerAxis true F‖ ≤ ‖G-T‖ + ‖T-wienerAxis true F‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ 2*‖E‖*‖F‖+(ρ:ℝ)*‖F‖ := add_le_add (hG.trans
         (mul_le_mul_of_nonneg_left hT (by positivity))) (wienerThin_off_axis true ρ F)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
