import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticGradientColumns
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticJet

/-! # The real floor and gradient from the coefficients of a near-round quartic -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def roundQuarticRow : ℝ[X] :=
  monomial 4 (1 / 4) + monomial 2 (1 / 2) + monomial 0 (1 / 4)

private theorem round_degree : roundQuarticRow.natDegree ≤ 4 :=
  (natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le (natDegree_monomial_le ..) ((natDegree_monomial_le ..).trans (by decide))))
    ((natDegree_monomial_le ..).trans (by decide)))

theorem round_quartic_components :
    homogeneousGradient 4 roundQuarticRow =
      (homogeneousWiener 3 (X * (1 + X ^ 2)), homogeneousWiener 3 (1 + X ^ 2)) := by
  rw [homogeneousGradient_quartic _ round_degree]
  have hx : roundQuarticRow.derivative = X * (1 + X ^ 2) := by
    apply Polynomial.funext
    intro x
    norm_num [roundQuarticRow, derivative_monomial, eval_monomial] <;> ring
  have hy : transverseQuarticDerivative roundQuarticRow = 1 + X ^ 2 := by
    apply Polynomial.funext
    intro x
    norm_num [roundQuarticRow, transverseQuarticDerivative, derivative_monomial, eval_monomial] <;> ring
  rw [hx, hy]

private theorem round_quartic_value (x : Fin 2 → ℝ) :
    quarticAtPoint x (homogeneousWiener 4 roundQuarticRow) = ((x 0)^2 + (x 1)^2)^2 / 4 := by
  simp only [roundQuarticRow, map_add, homogeneousWiener_monomial, map_smul, smul_eq_mul]
  norm_num [quarticAtPoint_monomial]
  ring

theorem eval_quartic_error (q : ℝ[X]) (hd : q.natDegree ≤ 4) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ i, ‖q.coeff i‖ ≤ ε) (x : Fin 2 → ℝ) :
    |quarticAtPoint x (homogeneousWiener 4 q)| ≤ 5 * ε * ‖x‖^4 := by
  have hh (i : ℕ) (hi : i ∈ q.support) : i ≤ 4 := (le_natDegree_of_mem_supp _ hi).trans hd
  have hn (i : Fin 2) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
  have hm (i : ℕ) (hi : i ∈ q.support) : |x 0|^i * |x 1|^(4-i) ≤ ‖x‖^4 := by
    calc _ ≤ ‖x‖^i * ‖x‖^(4-i) := mul_le_mul
           (pow_le_pow_left₀ (abs_nonneg _) (hn _) _) (pow_le_pow_left₀ (abs_nonneg _) (hn _) _)
           (pow_nonneg (abs_nonneg _) _) (by positivity)
         _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hh i hi)]
  rw [homogeneousWiener_sum, map_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _i ∈ q.support, ε * ‖x‖^4 := by
         apply sum_le_sum
         intro i hi
         rw [map_smul, smul_eq_mul, quarticAtPoint_monomial x (i,4-i) (by dsimp; have := hh i hi; omega)]
         simp only [abs_mul, abs_pow]
         exact mul_le_mul (hc i) (hm i hi) (by positivity) hε
       _ ≤ _ := by
         have hcard : (q.support.card : ℝ) ≤ 5 := by exact_mod_cast
           (card_le_card (q.supp_subset_range (by omega : q.natDegree < 5))).trans_eq (card_range _)
         simpa [nsmul_eq_mul, mul_assoc] using mul_le_mul_of_nonneg_right hcard
           (mul_nonneg hε (pow_nonneg (norm_nonneg x) 4))

set_option maxHeartbeats 850000 in
/-- The actual directional quartic is uniformly positive and bounded and its two Wiener
gradients are controlled by the same five ordinary Taylor coefficients. -/
theorem round_taylor_fourth {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 40)
    (hc : ∀ i, ‖((realBinaryRow p 4) - roundQuarticRow).coeff i‖ ≤ ε) :
    (∀ x : Fin 2 → ℝ, ‖x‖^4 / 8 ≤ directionalCoeff p (realSlice x) 4 ∧
      directionalCoeff p (realSlice x) 4 ≤ 2 * ‖x‖^4) ∧
    let g := homogeneousGradient 4 (realBinaryRow p 4)
    ‖g.1 - homogeneousWiener 3 (X * (1 + X ^ 2))‖ +
      ‖g.2 - homogeneousWiener 3 (1 + X ^ 2)‖ ≤ 40 * ε := by
  let q := realBinaryRow p 4
  let E := q - roundQuarticRow
  have hq : q.natDegree ≤ 4 := binaryRow_degree _
  have hd : E.natDegree ≤ 4 := (natDegree_sub_le ..).trans (max_le hq round_degree)
  constructor
  · intro x
    have hu := eval_quartic_error E hd hε hc x
    dsimp only [E, q] at hu
    rw [map_sub, map_sub, round_quartic_value, quarticAtPoint_eval, fourthTaylorRow_eval] at hu
    have h₀ : (x 0)^2 ≤ ‖x‖^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (x 0)) (norm_le_pi_norm x 0) 2)
    have h₁ : (x 1)^2 ≤ ‖x‖^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (x 1)) (norm_le_pi_norm x 1) 2)
    have hmax : ‖x‖^2 ≤ (x 0)^2 + (x 1)^2 := by
      have hh : ‖x‖ ≤ max |x 0| |x 1| := by
        apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left ..))).mpr
        intro i; fin_cases i <;> first | exact le_max_left .. | exact le_max_right ..
      rcases le_total |x 0| |x 1| with h | h
      · rw [max_eq_right h] at hh
        have hp := pow_le_pow_left₀ (norm_nonneg x) hh 2
        rw [sq_abs] at hp
        linarith only [hp, sq_nonneg (x 0)]
      · rw [max_eq_left h] at hh
        have hp := pow_le_pow_left₀ (norm_nonneg x) hh 2
        rw [sq_abs] at hp
        linarith only [hp, sq_nonneg (x 1)]
    have hl := pow_le_pow_left₀ (sq_nonneg ‖x‖) hmax 2
    have hh := pow_le_pow_left₀ (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_le_add h₀ h₁) 2
    obtain ⟨hl',hu'⟩ := abs_le.mp hu
    have hεx := mul_le_mul_of_nonneg_right hsmall (pow_nonneg (norm_nonneg x) 4)
    constructor <;> nlinarith only [hl', hu', hl, hh, hεx, pow_nonneg (norm_nonneg x) 4]
  · intro g
    have hg : homogeneousGradient 4 E = g - homogeneousGradient 4 roundQuarticRow := by
      rw [homogeneousGradient_quartic _ hd, show g = homogeneousGradient 4 q from rfl,
        homogeneousGradient_quartic _ hq, homogeneousGradient_quartic _ round_degree]
      have htr : transverseQuarticDerivative E =
          transverseQuarticDerivative q - transverseQuarticDerivative roundQuarticRow := by
        simp only [E, transverseQuarticDerivative, map_sub, mul_sub]
        abel
      rw [htr, show E.derivative = q.derivative - roundQuarticRow.derivative from map_sub _ _ _, map_sub, map_sub]
      rfl
    have H := (homogeneousWiener_estimate 4 E hd hε hc).2
    rw [hg, round_quartic_components] at H
    exact (add_le_add ((le_max_left ..).trans H) ((le_max_right ..).trans H)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
