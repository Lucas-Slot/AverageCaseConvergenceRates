import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticLineBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest

/-! Transfer of a local real polynomial approximation to a complex chart by a
one-dimensional Taylor remainder and Bernstein--Walsh growth. -/

noncomputable section

open Set Metric Finset Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def complexLineTaylor (p : FormalMultilinearSeries ℂ ℂ ℂ) (k : ℕ) : ℂ[X] :=
  ∑ j ∈ range (k+1), Polynomial.monomial j (p.coeff j)

theorem complexLineTaylor_degree (p : FormalMultilinearSeries ℂ ℂ ℂ) (k : ℕ) :
    (complexLineTaylor p k).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_monomial_le ..).trans (by have := mem_range.mp hj; omega)

theorem complexLineTaylor_remainder {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ (R:ℝ)/2) :
    ‖f z - (complexLineTaylor p k).eval z‖ ≤ 2*M*(‖z‖/(R:ℝ))^(k+1) := by
  have H := directional_taylor_control hp hR hd hb z
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  have hR' : 0 < (R:ℝ) := hR
  have h := geometric_taylor_remainder (H.2 (by linarith)) hM (by positivity)
    ((div_le_iff₀ hR').mpr (by linarith)) H.1 (k+1)
  simpa only [complexLineTaylor,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm] using h

/-- A real-interval error for a quartic controls the error at the imaginary unit
with a fifth-order remainder from the outer scale. -/
theorem quartic_complex_line_error {f : ℂ → ℂ} {R : NNReal} (hR : 2 ≤ (R:ℝ))
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    (Q : ℂ[X]) (hQ : Q.natDegree ≤ 4) {η : ℝ} (herr : ∀ t : ℝ, |t| ≤ 1 → ‖f t-Q.eval (t:ℂ)‖ ≤ η) :
    ‖f I-Q.eval I‖ ≤ 81*η+164*M/(R:ℝ)^5 := by
  have hR' : 0 < (R:ℝ) := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  obtain ⟨p,hp⟩ := hf 0 (mem_closedBall_self R.coe_nonneg)
  let T := complexLineTaylor p 4
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z-T.eval z‖ ≤ 2*M/(R:ℝ)^5 := by
    have H := complexLineTaylor_remainder hp (show 0 < R from hR')
      (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb 4 (show ‖z‖ ≤ (R:ℝ)/2 by linarith)
    apply H.trans
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hz 5
    rw [div_pow]
    calc 2*M*(‖z‖^5/(R:ℝ)^5) ≤ 2*M*(1^5/(R:ℝ)^5) := by gcongr
         _ = _ := by ring
  have hbound (t : ℝ) (ht : |t| ≤ 1) : ‖(T-Q).eval (t:ℂ)‖ ≤ 2*M/(R:ℝ)^5+η := by
    rw [eval_sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (f t) _).trans
    rw [norm_sub_rev (T.eval (t:ℂ))]
    exact add_le_add (he _ (by simpa [Real.norm_eq_abs] using ht)) (herr t ht)
  have hg := scalar_interval_growth ((natDegree_sub_le ..).trans (max_le (complexLineTaylor_degree p 4) hQ)) hbound I
  norm_num [eval_sub] at hg
  have hh := norm_sub_le_norm_sub_add_norm_sub (f I) (T.eval I) (Q.eval I)
  apply hh.trans
  apply (add_le_add (he I (by simp)) hg).trans_eq
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
