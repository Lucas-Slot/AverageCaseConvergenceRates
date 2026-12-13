import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinQuarticGrowth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticJet
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineFields

/-! Cone estimates for shallow leading quartics, valid for the full
deformed low polynomial away from its real interior image. -/

noncomputable section
open Real Set Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem twoLineQuartic_value (a b c α β : ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (wienerQuartic (homogeneousWiener 4 (twoLineQuartic a b c α β))) =
      a*x 0^4+α*a*x 0^3*x 1+c*x 0^2*x 1^2+β*b*x 0*x 1^3+b*x 1^4 := by
  have he : twoLineQuartic a b c α β = monomial 4 a+monomial 3 (α*a)+monomial 2 c+monomial 1 (β*b)+monomial 0 b := by
    apply Polynomial.funext
    intro w
    simp [twoLineQuartic,eval_monomial]
  rw [← quarticAtPoint_eval,he]
  simp only [map_add,homogeneousWiener_monomial,map_smul,smul_eq_mul]
  norm_num [quarticAtPoint_monomial] <;> ring

theorem twoLineQuartic_floor {a b c α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 2*α^2*a ≤ c) (hβ : 2*β^2*b ≤ c) (x : Fin 2 → ℝ) :
    (a*x 0^4+b*x 1^4+c*x 0^2*x 1^2)/2 ≤
      MvPolynomial.eval x (wienerQuartic (homogeneousWiener 4 (twoLineQuartic a b c α β))) := by
  rw [twoLineQuartic_value]
  nlinarith only [mul_nonneg ha (sq_nonneg (x 0^2+α*x 0*x 1)),
    mul_nonneg hb (sq_nonneg (x 1^2+β*x 0*x 1)),
    mul_le_mul_of_nonneg_right hα (mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))),
    mul_le_mul_of_nonneg_right hβ (mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]

theorem thin_quartic_cone (e : Bool) (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (F : BidiskWiener) (x : Fin 2 → ℝ) (hx : 1/4 ≤ ‖x‖) (hcone : ‖x‖ ≤ |x (tangentIndex e)|) :
    let a : ℝ := if e then (r:ℝ) else (t:ℝ)
    |MvPolynomial.eval x (wienerQuartic F)| ≤
      (256*thinSize r t F)*(a^2*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) := by
  intro a
  let R := max 1 ‖x‖
  let w := |x (tangentIndex e)|
  let v := |x (normalIndex e)|
  have hw : R ≤ 4*w := max_le (by linarith only [hx,hcone]) (by linarith only [hcone,abs_nonneg (x (tangentIndex e))])
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left ..)
  have he : v^2*w^2=(x 0)^2*(x 1)^2 := by cases e <;> simp [v,w,normalIndex,tangentIndex,sq_abs,mul_comm]
  have hw₄ : w^4=(x (tangentIndex e))^4 := by dsimp only [w]; rw [← abs_pow,abs_of_nonneg (by positivity)]
  have hs : 0 ≤ thinSize r t F := (norm_nonneg _).trans (thinSize_controls r t hr ht _).1
  apply (thin_quartic_growth e r t hr ht F x).trans
  change thinSize r t F*(a^2*R^4+v^2*R^2) ≤ _
  rw [← he,← hw₄]
  calc _ ≤ thinSize r t F*(a^2*(4*w)^4+v^2*(4*w)^2) := by gcongr
       _ ≤ _ := by nlinarith only [mul_nonneg hs (mul_nonneg (sq_nonneg v) (sq_nonneg w))]

theorem nonnegative_of_thin_cones {Q : MvPolynomial (Fin 2) ℝ} (r t : DiskCompression)
    (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) {κ : ℝ} (F : BidiskWiener) (hF : 256*thinSize r t F ≤ κ)
    (hQ : ∀ (e : Bool) (x : Fin 2 → ℝ), ‖x‖ ≤ |x (tangentIndex e)| →
      let a : ℝ := if e then (r:ℝ) else (t:ℝ)
      κ*(a^2*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2) ≤ MvPolynomial.eval x Q)
    (hin : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/4 → 0 ≤ MvPolynomial.eval x (Q+wienerQuartic F)) :
    ∀ x : Fin 2 → ℝ, 0 ≤ MvPolynomial.eval x (Q+wienerQuartic F) := by
  intro x
  by_cases hx : ‖x‖ ≤ 1/4
  · exact hin x hx
  have H (e : Bool) (h : ‖x‖ ≤ |x (tangentIndex e)|) : 0 ≤ MvPolynomial.eval x (Q+wienerQuartic F) := by
    let a : ℝ := if e then (r:ℝ) else (t:ℝ)
    have h' := (thin_quartic_cone e r t hr ht F x (le_of_not_ge hx) h).trans
      ((mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ a^2*(x (tangentIndex e))^4+(x 0)^2*(x 1)^2)).trans (hQ e x h))
    rw [map_add]
    linarith only [(abs_le.mp h').1]
  by_cases h : |x 0| ≤ |x 1|
  · apply H false
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    fin_cases i <;> first | exact h | exact le_rfl
  · apply H true
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro i
    fin_cases i <;> first | exact le_of_not_ge h | exact le_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
