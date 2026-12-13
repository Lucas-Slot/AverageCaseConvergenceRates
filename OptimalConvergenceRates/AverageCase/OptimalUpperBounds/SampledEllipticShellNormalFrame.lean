import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMidpoint

/-! # Exact conformal frame from the squared gap of the upper roots -/

noncomputable section

open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Translating the midpoint by half the imaginary squared root gap and
rescaling makes the quartic exactly radial plus a pure fourth harmonic. -/
theorem elliptic_midpoint_frame_identity (α β d : ℝ)
    (hd : d^2 = 1+α-(-β/2)^2) (x : ℝ) :
    let s := -β/2
    let u := d^2*(α-2*s^2)/8
    let v := d^3*s/4
    let γ := d^4/4-u
    (midpointQuarticRow α β).eval (d*x+s) =
      γ*(x^2+1)^2 + u*(x^4-6*x^2+1) + v*(4*x^3-4*x) := by
  intro s u v γ
  have hp : (midpointQuarticRow α β).eval (d*x+s) =
      (((d*x+s)^2-1-α)^2+(2*(d*x+s)+β)^2)/4 := by
    simp only [midpointQuarticRow,roundQuarticRow,eval_add,eval_monomial]
    ring
  change d^2 = 1+α-s^2 at hd
  rw [hp,show (d*x+s)^2-1-α = d^2*(x^2-1)+2*s*d*x by linear_combination hd,
    show 2*(d*x+s)+β = 2*d*x by dsimp [s]; ring]
  dsimp [γ,u,v]
  linear_combination (d^2*(x^4-6*x^2+1)-d^2*(x^2+1)^2)/8 * hd


/-- The prescribed shear and positive vertical scale differ from the
identity by at most twice the size of the squared root gap. -/
theorem elliptic_midpoint_frame_size {α β : ℝ} (h : |α|+|β| ≤ 1/4) :
    let s := -β/2
    let d := Real.sqrt (1+α-s^2)
    1/2 ≤ d ∧ d ≤ 2 ∧ d^2 = 1+α-s^2 ∧ |s|+|d-1| ≤ 2*(|α|+|β|) := by
  intro s d
  have ha := abs_le.mp (show |α| ≤ 1/4 by linarith only [h,abs_nonneg β])
  have hb : |β| ≤ 1/4 := by linarith only [h,abs_nonneg α]
  have hs : |s| = |β|/2 := by simp [s,abs_div]
  have hs₂ : 2*s^2 ≤ |β| := by
    have H := mul_le_mul_of_nonneg_right hb (abs_nonneg β)
    dsimp [s]
    nlinarith only [H,sq_abs β,abs_nonneg β]
  have hr : 1/2 ≤ 1+α-s^2 := by linarith only [ha.1,hs₂,hb]
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d^2 = 1+α-s^2 := Real.sq_sqrt (by linarith only [hr])
  have hdlo : 1/2 ≤ d := by
    by_contra! hh
    nlinarith only [mul_self_lt_mul_self hd hh,hd₂,hr]
  have hdhi : d ≤ 2 := by
    by_contra! hh
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 2) hh,hd₂,ha.2,sq_nonneg s]
  have H : |d-1| ≤ |α|+|β| := by
    calc _ ≤ |d-1| * (d+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hd])
         _ = |d^2-1| := by rw [← abs_of_nonneg (show 0 ≤ d+1 by positivity),← abs_mul]; congr 1; ring
         _ = |α-s^2| := by rw [hd₂]; congr 1; ring
         _ ≤ |α|+|s^2| := abs_sub _ _
         _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg s)]; linarith only [hs₂,abs_nonneg β]
  exact ⟨hdlo,hdhi,hd₂,by linarith only [hs,H,abs_nonneg α,abs_nonneg β]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
