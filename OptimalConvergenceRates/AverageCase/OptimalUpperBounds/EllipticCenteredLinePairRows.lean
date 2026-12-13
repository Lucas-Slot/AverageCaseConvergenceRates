import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredModelBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellQuartic

/-! The cubic and quartic rows of the centered elliptic model in the normalization
where the round quartic has coefficient one quarter. -/

noncomputable section

open Set Metric Complex Finset Polynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_scaled_direction (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (t : ℝ) (x : Fin 2 → ℂ) (i : ℕ) :
    directionalCoeff ((t:ℂ) • p) x i = t*directionalCoeff p x i := by
  change ((t:ℂ)*p i (fun _ ↦ x)).re = _
  simp [Complex.mul_re,directionalCoeff]

theorem elliptic_centered_linepair_rows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (d a : ℝ) (l H c T k : ℂ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z) :
    let q := (((1/4:ℝ):ℂ) • p)
    (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff q (realSlice x) 3| ≤ 2*(‖c‖+‖T‖)) ∧
      ∀ j, |(realBinaryRow q 4).coeff j-roundQuarticRow.coeff j| ≤ 2*‖k‖ := by
  intro q
  constructor
  · intro x hx
    let z : ℂ := ⟨x 0,x 1⟩
    have hz : ellipticPlanePoint z = x := by ext1 i; fin_cases i <;> rfl
    have h₀ : |x 0| ≤ 1 := (norm_le_pi_norm x 0).trans hx
    have h₁ : |x 1| ≤ 1 := (norm_le_pi_norm x 1).trans hx
    have hb : ‖z‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      change |x 0|+|x 1| ≤ 2
      linarith only [h₀,h₁])
    have he := (elliptic_centered_taylor_rows p d a l H c T k hjet z).2.2.1
    rw [hz] at he
    rw [elliptic_scaled_direction,he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    have H₁ : |(c*z^3).re| ≤ ‖c‖*2^3 := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 3) (norm_nonneg _))
    have H₂ : |(T*z).re*normSq z| ≤ (‖T‖*2)*2^2 := by
      rw [abs_mul,abs_of_nonneg (normSq_nonneg _),Complex.normSq_eq_norm_sq]
      apply mul_le_mul ((Complex.abs_re_le_norm _).trans (by rw [norm_mul]; gcongr))
        (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) (by positivity)
    linarith only [abs_add_le (c*z^3).re ((T*z).re*normSq z),H₁,H₂]
  · let Q : ℝ[X] := monomial 4 (k.re/4)+monomial 3 (-k.im)+monomial 2 (-3*k.re/2)+monomial 1 k.im+monomial 0 (k.re/4)
    have hq : realBinaryRow q 4=roundQuarticRow+Q := by
      apply Polynomial.funext
      intro x
      let z : ℂ := ⟨x,1⟩
      have he := (elliptic_centered_taylor_rows p d a l H c T k hjet z).2.2.2
      have hz : ellipticPlanePoint z = ![x,1] := rfl
      rw [hz] at he
      rw [realBinaryRow_eval,elliptic_scaled_direction,he]
      norm_num [Q,roundQuarticRow,eval_monomial,z,Complex.normSq_apply,pow_succ,
        Complex.mul_re,Complex.mul_im] <;> ring
    intro j
    rw [hq,coeff_add,add_sub_cancel_left]
    have hre := Complex.abs_re_le_norm k
    have him := Complex.abs_im_le_norm k
    by_cases hj : j ≤ 4
    · interval_cases j <;> simp [Q,coeff_monomial,abs_mul,abs_div] <;> linarith only [hre,him,norm_nonneg k]
    · have h₀ : 0 ≠ j := by omega
      have h₁ : 1 ≠ j := by omega
      have h₂ : 2 ≠ j := by omega
      have h₃ : 3 ≠ j := by omega
      have h₄ : 4 ≠ j := by omega
      simp [Q,coeff_monomial,coeff_C,h₀,h₀.symm,h₁,h₂,h₃,h₄,norm_nonneg]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
