import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticLineBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskTwoSquares

/-! Quadratic truncations of the one-dimensional analytic square factors give
a global lower bound for each quartic restriction at the stopped scale. -/

noncomputable section

open Set Metric Finset Complex Polynomial
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def lineTaylor (p : FormalMultilinearSeries ℂ ℂ ℂ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k+1), Polynomial.monomial j (p.coeff j).re

theorem lineTaylor_natDegree (p : FormalMultilinearSeries ℂ ℂ ℂ) (k : ℕ) :
    (lineTaylor p k).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le ..).trans (by have := mem_range.mp hj; omega)

theorem lineTaylor_remainder {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (k : ℕ) {x : ℝ} (hx : |x| ≤ (R:ℝ)/2) :
    |(f x).re - (lineTaylor p k).eval x| ≤ 2*M*(|x|/(R:ℝ))^(k+1) := by
  have H := directional_taylor_control hp hR hd hb (x:ℂ)
  have he (j) : (p j (fun _ ↦ (x:ℂ))).re = (p.coeff j).re * x^j := by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,← ofReal_pow]
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,mul_comm]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  have hR' : 0 < (R:ℝ) := hR
  simp only [norm_real,Real.norm_eq_abs] at H
  have hs := geometric_taylor_remainder (H.2 (by linarith)) hM (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) H.1 (k+1)
  have hh := (Complex.abs_re_le_norm _).trans hs
  simpa only [lineTaylor,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Complex.sub_re,
    Complex.re_sum,he] using hh

/-- If the values of a real square root are `O(r²)` on the inner interval and
its quadratic truncation error is `O(r³)`, squaring costs only `O(r⁵)`. -/
theorem square_truncation_error {v p F C r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hv : |v| ≤ F*r^2) (hp : |v-p| ≤ C*r^3) :
    |v^2-p^2| ≤ C*(2*F+C)*r^5 := by
  have hr' : r^3 ≤ r^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hr₁
  have hsum : |v+p| ≤ (2*F+C)*r^2 := by
    have hh := norm_sub_le (2*v) (v-p)
    simp only [Real.norm_eq_abs] at hh
    rw [show 2*v-(v-p)=v+p by ring, abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    linarith [mul_le_mul_of_nonneg_left hr' hC]
  rw [show v^2-p^2=(v-p)*(v+p) by ring, abs_mul]
  calc _ ≤ (C*r^3)*((2*F+C)*r^2) := mul_le_mul hp hsum (abs_nonneg _) (by positivity)
       _ = _ := by ring

/-- On a stopped line in unit parent coordinates, the global quartic loss is
of order `r⁵ (1+(x/r)⁴)`. It suffices to know its Taylor error and the actual
function values on the short real interval. -/
theorem stopped_line_quartic_lower {f : ℂ → ℂ} {M F C r : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hC : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1/4) (Q : ℝ[X]) (hQ : Q.natDegree ≤ 4)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hn : NonnegativeDiameter f 1)
    (hb : ∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2)
    (hval : ∀ x : ℝ, |x| ≤ r → (f x).re ≤ F^2*r^4)
    (herr : ∀ x : ℝ, |x| ≤ r → |Q.eval x - (f x).re| ≤ C*r^5) (x : ℝ) :
    -(81*((C+2*(16*M)*(2*F+16*M))*r^5)*(1+(x/r)^4)) ≤ Q.eval x := by
  obtain ⟨u,v,hu,hv,hbound,hid⟩ := analytic_disk_two_squares zero_lt_one hf hn hb
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  obtain ⟨p,hp⟩ := hu 0 hz
  obtain ⟨q,hq⟩ := hv 0 hz
  have trunc {g : ℂ → ℂ} {s : FormalMultilinearSeries ℂ ℂ ℂ}
      (hs : HasFPowerSeriesAt g s 0) (hg : AnalyticOnNhd ℂ g (ball 0 1))
      (hb' : ∀ z ∈ ball 0 1, ‖g z‖^2 ≤ M^2) (t : ℝ) (ht : |t| ≤ r) :
      |(g t).re - (lineTaylor s 2).eval t| ≤ (16*M)*r^3 := by
    let R : NNReal := 1/2
    have H : closedBall (0:ℂ) R ⊆ ball 0 1 := closedBall_subset_ball (by norm_num [R])
    have hh := lineTaylor_remainder hs (by norm_num [R] : 0 < R)
      (fun z hz ↦ (hg z (H hz)).differentiableAt.differentiableWithinAt)
      (M := M) (fun z hz ↦ by nlinarith [hb' z (H hz), norm_nonneg (g z)]) 2
      (x := t) (by norm_num [R]; linarith)
    apply hh.trans
    have hpow := pow_le_pow_left₀ (abs_nonneg t) ht 3
    norm_num [R] at *
    nlinarith [mul_le_mul_of_nonneg_left hpow hM]
  apply quartic_global_lower_of_line_squares hQ (lineTaylor_natDegree p 2) (lineTaylor_natDegree q 2) hr _ x
  intro t ht
  have hzt : (t:ℂ) ∈ ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]; linarith
  obtain ⟨huR,hvR,he⟩ := hid t hzt
  have hsum : (u t).re^2 + (v t).re^2 = (f t).re := by
    simpa [sq,mul_re,huR,hvR] using congrArg Complex.re he
  have hroot (z w : ℝ) (hz : z^2+w^2 = (f t).re) : |z| ≤ F*r^2 := by
    nlinarith [hval t ht,sq_nonneg w,sq_abs z,mul_nonneg hF (sq_nonneg r),abs_nonneg z]
  have h₁ := square_truncation_error hr.le (by linarith) hF (by positivity : 0 ≤ 16*M)
    (hroot _ _ hsum) (trunc hp hu (fun z hz ↦ (hbound z hz).1) t ht)
  have h₂ := square_truncation_error hr.le (by linarith) hF (by positivity : 0 ≤ 16*M)
    (hroot _ _ (by rw [add_comm]; exact hsum)) (trunc hq hv (fun z hz ↦ (hbound z hz).2) t ht)
  apply abs_le.mpr
  have he' := abs_le.mp (herr t ht)
  obtain ⟨hl,hu'⟩ := abs_le.mp h₁
  obtain ⟨hl',hu''⟩ := abs_le.mp h₂
  constructor <;> linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
