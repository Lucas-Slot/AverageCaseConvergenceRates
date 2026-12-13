import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChord

/-! # Exact signed lines for the centered elliptic Taylor polynomial -/

noncomputable section

open Complex Polynomial
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The projective line normal to the unit vector with complex coordinate `n`. -/
def ellipticNormalLine (n : ℂ) : ℝ[X] := C n.re*X+C n.im

theorem circleEval_ellipticNormalLine (n : ℂ) :
    circleEval (ellipticNormalLine n) = I*conj n := by
  simp only [ellipticNormalLine,map_add,map_mul,circleEval_C,circleEval_X]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- At the repeated complex direction the square of a pair of unit linear forms
has modulus one, uniformly when the two projective directions coalesce. -/
theorem elliptic_line_pair_fourth (n m : ℂ) (hn : ‖n‖=1) (hm : ‖m‖=1) :
    ‖circleEval ((ellipticNormalLine n * ellipticNormalLine m)^2)‖ = 1 := by
  simp [circleEval_ellipticNormalLine,norm_mul,hn,hm]

/-- Subtracting a pair of real line squares therefore produces an angular
quartic of size at least its weight minus the original angular quartic. -/
theorem elliptic_line_pair_subtraction (Q : ℝ[X]) (n m : ℂ) (hn : ‖n‖=1) (hm : ‖m‖=1)
    {t : ℝ} (ht : 0 ≤ t) :
    t - ‖circleEval Q‖ ≤ ‖circleEval (Q-C t*(ellipticNormalLine n*ellipticNormalLine m)^2)‖ := by
  let L := (ellipticNormalLine n*ellipticNormalLine m)^2
  have hw : ‖circleEval (C t*L)‖ = t := by
    rw [map_mul,circleEval_C,norm_mul,elliptic_line_pair_fourth n m hn hm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht,mul_one]
  rw [map_sub]
  have h := norm_sub_norm_le (circleEval (C t*L)) (circleEval Q)
  rwa [hw,norm_sub_rev] at h

/-- The exact fourth harmonic in the Taylor quotient along the signed chord
at its radial minimizer costs at most `18 |k| |v|²`. -/
theorem elliptic_chord_quartic_error (k v e : ℂ) (he : ‖e‖ = 1) :
    let q := -2 * (v*conj e).re
    |6*(k*v^2*e^2).re + 4*q*(k*v*e^3).re + q^2*(k*e^4).re| ≤ 18*‖k‖*‖v‖^2 := by
  intro q
  have hq : |q| ≤ 2*‖v‖ := by
    dsimp [q]
    rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
    simpa [norm_mul,he] using Complex.abs_re_le_norm (v*conj e)
  have h₁ : |(k*v^2*e^2).re| ≤ ‖k‖*‖v‖^2 := by
    exact (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul,norm_pow,he,one_pow,mul_one])
  have h₂ : |(k*v*e^3).re| ≤ ‖k‖*‖v‖ := by
    exact (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul,norm_pow,he,one_pow,mul_one])
  have h₃ : |(k*e^4).re| ≤ ‖k‖ := by
    exact (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul,norm_pow,he,one_pow,mul_one])
  calc
    _ ≤ (|6*(k*v^2*e^2).re| + |4*q*(k*v*e^3).re|) + |q^2*(k*e^4).re| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ 6*(‖k‖*‖v‖^2) + 4*(2*‖v‖)*(‖k‖*‖v‖) + (2*‖v‖)^2*‖k‖ := by
      simp only [abs_mul,abs_pow]
      gcongr <;> norm_num
    _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
