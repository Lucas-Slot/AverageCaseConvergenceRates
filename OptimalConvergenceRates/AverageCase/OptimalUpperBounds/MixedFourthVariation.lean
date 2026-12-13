import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifthStrip

/-! The mixed fourth-coordinate change on the physical stationary parabola.
It leaves the straight-line jet and the stationary quartic fixed and varies
the stationary fifth by exactly the selected component of the graph bend. -/

noncomputable section

open Set MeasureTheory Polynomial Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedFourthVariation (P : Polynomial (Polynomial ℝ)) (t : ℝ) :=
  P + Polynomial.monomial 1 (Polynomial.monomial 3 t)

theorem mixedFourthVariation_straight (P : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (mixedFourthVariation P t).eval 0 = P.eval 0 := by simp [mixedFourthVariation]

theorem mixedFourthVariation_parabola (P : Polynomial (Polynomial ℝ)) (b t : ℝ) :
    (mixedFourthVariation P t).eval (C b*X^2) = P.eval (C b*X^2)+Polynomial.monomial 5 (b*t) := by
  simp only [mixedFourthVariation,eval_add,eval_monomial,pow_one]
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul]
  ring

theorem mixedFourthVariation_low (P : Polynomial (Polynomial ℝ)) (b t : ℝ) {k : ℕ} (hk : k ≤ 4) :
    ((mixedFourthVariation P t).eval (C b*X^2)).coeff k = (P.eval (C b*X^2)).coeff k := by
  simp [mixedFourthVariation_parabola,coeff_monomial,show 5 ≠ k by omega]

theorem mixedFourthVariation_fifth (P : Polynomial (Polynomial ℝ)) (b t : ℝ) :
    ((mixedFourthVariation P t).eval (C b*X^2)).coeff 5 = (P.eval (C b*X^2)).coeff 5 + b*t := by
  simp [mixedFourthVariation_parabola]

/-- Joint volume of the physical mixed cubic/fourth test. The parabola's bend
has a translated affine zero in the cubic variable. The frozen function can
depend on that variable, including through the straight fifth forced by the
quartic chart denominator. -/
theorem mixedFourthVariation_strip {B ε H : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hH : 0 < H)
    (hsmall : H*ε ≤ 1) (u₀ : ℝ) (P : ℝ → Polynomial (Polynomial ℝ))
    (hP : ∀ i j, Measurable fun u ↦ ((P u).coeff i).coeff j) :
    let b (u : ℝ) := (u-u₀)/H
    let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
    (μ.prod μ) {z : ℝ × ℝ |
      |((mixedFourthVariation (P z.1) z.2).eval (C (b z.1)*X^2)).coeff 5| ≤ ε} ≤
      ENNReal.ofReal ((2*max 1 B)*(H*ε)*(2*B+2*Real.log (H*ε)⁻¹)) := by
  intro b μ
  let d (u : ℝ) := H*((P u).eval (C (b u)*X^2)).coeff 5
  have hb : Measurable b := (measurable_id.sub measurable_const).div_const H
  have hd : Measurable d := by
    simp only [d,parabola_fifth]
    exact measurable_const.mul (((hP 0 5).add (hb.mul (hP 1 3))).add ((hb.pow_const 2).mul (hP 2 1)))
  have ht := physical_fifth_strip_area hB (mul_pos hH hε) hsmall u₀ (fun u ↦ u-u₀) d
    (measurable_id.sub measurable_const) hd (fun _ _ ↦ le_rfl)
  apply (measure_mono ?_).trans ht
  intro z hz
  change |((mixedFourthVariation (P z.1) z.2).eval _).coeff 5| ≤ ε at hz
  rw [mixedFourthVariation_fifth] at hz
  change |(z.1-u₀)*z.2+d z.1| ≤ H*ε
  have he : (z.1-u₀)*z.2 + d z.1 = H*(((P z.1).eval (C (b z.1)*X^2)).coeff 5+b z.1*z.2) := by
    dsimp [d]
    rw [mul_add,mul_comm (z.1-u₀) z.2,add_comm]
    congr 1
    dsimp [b]
    field_simp
  rw [he,abs_mul,abs_of_pos hH]
  exact mul_le_mul_of_nonneg_left hz hH.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
