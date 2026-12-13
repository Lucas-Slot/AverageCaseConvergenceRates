import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaTaylorTensor
import Mathlib.Algebra.Polynomial.Div

/-! The first Taylor coefficient missed by a trial polynomial for a
rational germ is the leading residual divided by the constant denominator. -/

noncomputable section

open Set Metric Complex Polynomial Filter Asymptotics
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem rational_curve_first_error (N D Q : ℂ[X]) (hD : D.eval 0 ≠ 0) (m : ℕ)
    (hR : ∀ i < m, (N-D*Q).coeff i=0) {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt g p 0) (hg : g =ᶠ[𝓝 0] fun z ↦ N.eval z/D.eval z) :
    (∀ i < m, p.coeff i=Q.coeff i) ∧ p.coeff m=Q.coeff m+(N-D*Q).coeff m/D.coeff 0 := by
  let c := (N-D*Q).coeff m/D.coeff 0
  let Q' := Q+C c*X^m
  have hd : D.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  have he : N-D*Q' = (N-D*Q)-(D*C c)*X^m := by dsimp [Q']; ring
  obtain ⟨P,hP⟩ := (Polynomial.X_pow_dvd_iff (f := N-D*Q') (n := m+1)).mpr (by
    intro i hi
    rw [he,coeff_sub,coeff_mul_X_pow']
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hl
    · simp [c]
      field_simp [hd] <;> ring
    · rw [if_neg (not_le.mpr hl),hR i hl,sub_zero])
  have hc : ContinuousAt (fun z : ℂ ↦ P.eval z/D.eval z) 0 :=
    P.continuous.continuousAt.div D.continuous.continuousAt hD
  have hb := hc.norm.tendsto.eventually_lt_const (show ‖P.eval 0/D.eval 0‖ < ‖P.eval 0/D.eval 0‖+1 by linarith)
  have he' : (fun z ↦ g z-Q'.eval z) =O[𝓝 0] (fun z : ℂ ↦ ‖z‖^(m+1)) := by
    apply IsBigO.of_bound (‖P.eval 0/D.eval 0‖+1)
    filter_upwards [hg,hb,D.continuous.continuousAt.eventually_ne hD] with z hval hbound hz
    rw [hval,show N.eval z/D.eval z-Q'.eval z=z^(m+1)*(P.eval z/D.eval z) by
      have hh := congrArg (Polynomial.eval z) hP
      simp only [eval_sub,eval_mul,eval_pow,eval_X] at hh
      field_simp [hz]
      linear_combination hh]
    simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_norm]
    exact (mul_le_mul_of_nonneg_left hbound.le (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm ..)
  have H (i : ℕ) (hi : i ≤ m) : p.coeff i=Q'.coeff i := by
    have H := coeff_zero_of_germ_error (hp.sub (polynomial_series_at_zero Q')) (Nat.lt_succ_of_le hi) he'
    change p.coeff i-(FormalMultilinearSeries.ofScalars ℂ Q'.coeff).coeff i=0 at H
    simpa using sub_eq_zero.mp H
  constructor
  · intro i hi
    rw [H i hi.le]
    simp [Q',coeff_mul_X_pow',not_le.mpr hi]
  · rw [H m le_rfl]
    simp [Q',c,coeff_mul_X_pow']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
