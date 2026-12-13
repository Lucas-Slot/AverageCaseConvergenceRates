import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalGrowth

/-! Extending local real-interval error for a quartic Taylor polynomial to the
entire line, as required before the planar Hilbert decomposition. -/

noncomputable section

open Set Metric Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem scalar_interval_growth {P : ℂ[X]} {d : ℕ} (hP : P.natDegree ≤ d) {M : ℝ}
    (hM : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (t:ℂ)‖ ≤ M) (z : ℂ) :
    ‖P.eval z‖ ≤ M*(1+2*‖z‖)^d := by
  let v (_ : Unit) := P
  have hv (u : ℂ) : ‖evalRowVector v u‖ = ‖P.eval u‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [evalRowVector,v]
  simpa only [hv] using interval_complex_growth (p := v) (fun _ ↦ hP)
    (fun t ht ↦ by rw [hv]; exact hM t ht) z

theorem quartic_interval_growth {p : ℝ[X]} (hp : p.natDegree ≤ 4) {r M : ℝ} (hr : 0 < r)
    (hb : ∀ x : ℝ, |x| ≤ r → |p.eval x| ≤ M) (x : ℝ) :
    |p.eval x| ≤ 81*M*(1+(x/r)^4) := by
  let P := (p.comp (C r * X)).map Complex.ofRealHom
  have hP : P.natDegree ≤ 4 := by
    calc P.natDegree ≤ (p.comp (C r * X)).natDegree := natDegree_map_le
         _ ≤ p.natDegree * (C r * X).natDegree := natDegree_comp_le
         _ ≤ 4*1 := Nat.mul_le_mul hp (by simp [hr.ne'])
         _ = _ := by norm_num
  have he (t : ℝ) : P.eval (t:ℂ) = ((p.eval (r*t):ℝ):ℂ) := by
    change ((p.comp (C r * X)).map Complex.ofRealHom).eval (Complex.ofRealHom t) = _
    rw [Polynomial.eval_map_apply, Polynomial.eval_comp]
    simp
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 (by simpa using hr.le))
  have hs := scalar_interval_growth hP (M := M) (fun t ht ↦ by
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hb _ (by rw [abs_mul,abs_of_pos hr]; exact mul_le_of_le_one_right hr.le ht)) ((x/r:ℝ):ℂ)
  rw [he, mul_div_cancel₀ _ hr.ne',Complex.norm_real,Complex.norm_real,Real.norm_eq_abs, Real.norm_eq_abs] at hs
  apply hs.trans
  have hpow : |x/r|^4 = (x/r)^4 := by rw [← abs_pow,abs_of_nonneg (by positivity)]
  by_cases h : |x/r| ≤ 1
  · have H : (1+2*|x/r|)^4 ≤ (3:ℝ)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    nlinarith [mul_le_mul_of_nonneg_left H hM,mul_nonneg hM (by positivity : 0 ≤ (x/r)^4)]
  · have H : (1+2*|x/r|)^4 ≤ (3*|x/r|)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    rw [mul_pow,hpow] at H
    nlinarith [mul_le_mul_of_nonneg_left H hM]

/-- A nonnegative quadratic-square approximation on a short real interval
provides a global quartic lower bound. The loss is proportional to the error at
the physical resolution. -/
theorem quartic_global_lower_of_line_squares {Q p q : ℝ[X]} (hQ : Q.natDegree ≤ 4)
    (hp : p.natDegree ≤ 2) (hq : q.natDegree ≤ 2) {r η : ℝ} (hr : 0 < r)
    (he : ∀ x : ℝ, |x| ≤ r → |Q.eval x - (p.eval x)^2 - (q.eval x)^2| ≤ η) (x : ℝ) :
    -(81*η*(1+(x/r)^4)) ≤ Q.eval x := by
  let P := Q-p^2-q^2
  have hP : P.natDegree ≤ 4 := by
    apply (natDegree_sub_le ..).trans (max_le _ _)
    · apply (natDegree_sub_le ..).trans (max_le hQ _)
      exact (natDegree_pow_le ..).trans (by omega)
    · exact (natDegree_pow_le ..).trans (by omega)
  have H := quartic_interval_growth (p := P) hP hr (fun t ht ↦ by simpa [P] using he t ht) x
  have hh := (abs_le.mp H).1
  simp only [P,eval_sub,eval_pow] at hh
  linarith [sq_nonneg (p.eval x),sq_nonneg (q.eval x)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
