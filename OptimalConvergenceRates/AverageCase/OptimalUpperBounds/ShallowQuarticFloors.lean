import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowConeBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SingleThinDivision

/-! Explicit transverse floors on both cones, including the cone
opposite a single isolated shallow direction. -/

noncomputable section
open Real Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem two_line_cone_floor {a b c α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 2*α^2*a ≤ c) (hβ : 2*β^2*b ≤ c) (e : Bool) (x : Fin 2 → ℝ) :
    min (1/2:ℝ) (c/2)*((if e then a else b)*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) ≤
      MvPolynomial.eval x (wienerQuartic (homogeneousWiener 4 (twoLineQuartic a b c α β))) := by
  let κ := min (1/2:ℝ) (c/2)
  have hc : κ*(x 0^2*x 1^2) ≤ c/2*(x 0^2*x 1^2) :=
    mul_le_mul_of_nonneg_right (min_le_right ..) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_trans _ (twoLineQuartic_floor ha hb hα hβ x)
  cases e
  · have hh := mul_le_mul_of_nonneg_right (show κ ≤ 1/2 from min_le_left ..) (mul_nonneg hb (pow_nonneg (sq_nonneg (x 1)) 2))
    change κ*(b*x 1^4+x 0^2*x 1^2) ≤ _
    nlinarith only [hh,hc,mul_nonneg ha (sq_nonneg (x 0^2))]
  · have hh := mul_le_mul_of_nonneg_right (show κ ≤ 1/2 from min_le_left ..) (mul_nonneg ha (pow_nonneg (sq_nonneg (x 0)) 2))
    change κ*(a*x 0^4+x 0^2*x 1^2) ≤ _
    nlinarith only [hh,hc,mul_nonneg hb (sq_nonneg (x 1^2))]

theorem quadratic_elliptic_floor {a b c η : ℝ} (ha : 0 < a) (hη : 0 < η) (hdet : 4*η^2 ≤ 4*a*c-b^2) (x y : ℝ) :
    η^2/(a+c)*(x^2+y^2) ≤ a*x^2+b*x*y+c*y^2 := by
  have hc : 0 < c := by
    by_contra! h
    nlinarith only [hdet,mul_nonpos_of_nonneg_of_nonpos ha.le h,sq_nonneg b,sq_pos_of_pos hη]
  rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos ha hc)]
  nlinarith only [sq_nonneg (a*x+b/2*y),sq_nonneg (b/2*x+c*y),
    mul_le_mul_of_nonneg_right hdet (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem single_line_cone_floor {a b c m η : ℝ} (ha : 0 < a) (hη : 0 < η) (hdet : 4*η^2 ≤ 4*a*c-b^2)
    (hm : 0 ≤ m) (e : Bool) (x : Fin 2 → ℝ) :
    min 1 (η^2/(a+c))*((if e then m else 1)*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) ≤
      MvPolynomial.eval x (wienerQuartic (homogeneousWiener 4 (shallowQuartic m a b c))) := by
  let κ := min 1 (η^2/(a+c))
  have hc : c ≠ 0 := by intro h; rw [h] at hdet; nlinarith only [hdet,sq_nonneg b,sq_pos_of_pos hη]
  have hQ : shallowQuartic m a b c=twoLineQuartic m c a 0 (b/c) := by
    simp [shallowQuartic,twoLineQuartic,div_mul_cancel₀ _ hc]
  rw [hQ,twoLineQuartic_value]
  simp only [zero_mul,zero_add,add_zero,div_mul_cancel₀ _ hc]
  have he := (mul_le_mul_of_nonneg_right (min_le_right 1 (η^2/(a+c))) (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))).trans
    (quadratic_elliptic_floor ha hη hdet (x 0) (x 1))
  have H := mul_le_mul_of_nonneg_right he (sq_nonneg (x 1))
  have h₁ : κ ≤ 1 := min_le_left ..
  have hκ : 0 ≤ κ := by
    have hc' : 0 < c := by
      by_contra! h
      nlinarith only [hdet,mul_nonpos_of_nonneg_of_nonpos ha.le h,sq_nonneg b,sq_pos_of_pos hη]
    dsimp [κ]; positivity
  change κ*(x 0^2+x 1^2)*x 1^2 ≤ _ at H
  cases e
  · change κ*(1*x 1^4+x 0^2*x 1^2) ≤ _
    nlinarith only [H,mul_nonneg hm (sq_nonneg (x 0^2))]
  · change κ*(m*x 0^4+x 0^2*x 1^2) ≤ _
    nlinarith only [H,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hm (sq_nonneg (x 0^2))),mul_nonneg hκ (sq_nonneg (x 1^2))]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
