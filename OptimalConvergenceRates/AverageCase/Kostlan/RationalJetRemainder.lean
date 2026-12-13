import OptimalConvergenceRates.AverageCase.Kostlan.RationalJetLaw
import Mathlib.Analysis.Normed.Group.Constructions

/-! The finite projective quotient jet approximates the actual rational chart at its order. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

/-- After clearing the denominator, every coefficient through the jet order vanishes.
This identifies the formal quotient with the usual Taylor jet even at a translated center. -/
theorem quotientJet_residual_coeff {n q : ℕ} (a p : MvPolynomial (Fin n) ℝ)
    (ha : MvPowerSeries.constantCoeff (a : MvPowerSeries _ ℝ) ≠ 0) {e : Fin n →₀ ℕ}
    (he : e.degree ≤ q) :
    let j := quotientJetEquiv (q := q) _ ha (finiteJet n q (p : MvPowerSeries _ ℝ))
    (p-a*j.val).coeff e = 0 := by
  let j := quotientJetEquiv (q := q) _ ha (finiteJet n q (p : MvPowerSeries _ ℝ))
  have h := (quotientJetEquiv (q := q) _ ha).symm_apply_apply (finiteJet n q (p : MvPowerSeries _ ℝ))
  change jetMul (a : MvPowerSeries _ ℝ) j = finiteJet n q (p : MvPowerSeries _ ℝ) at h
  have hc := congrArg (fun u : JetSpace n q ↦ u.val.coeff e) h
  change (((a:MvPowerSeries _ ℝ)*(j.val:MvPowerSeries _ ℝ)).truncTotal (q+1)).coeff e =
    ((p:MvPowerSeries _ ℝ).truncTotal (q+1)).coeff e at hc
  rw [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le he),
    MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_of_le he), ← MvPolynomial.coe_mul,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_coe] at hc
  exact sub_eq_zero.mpr hc.symm

/-- An explicit remainder bound, valid in the unit coordinate cube. -/
theorem eval_le_of_vanishing_jet {n q : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ e : Fin n →₀ ℕ, e.degree ≤ q → p.coeff e = 0)
    {w : Fin n → ℝ} (hw : ‖w‖ ≤ 1) :
    |eval w p| ≤ (∑ e ∈ p.support, |p.coeff e|)*‖w‖^(q+1) := by
  rw [eval_eq', sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e he
  have hdeg : q+1 ≤ e.degree := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp he) (hp e (by omega))
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp only [Finsupp.prod_fintype, abs_prod, abs_pow]
  calc _ ≤ ∏ i : Fin n, ‖w‖^(e i) := by
         apply prod_le_prod₀ (fun _ _ ↦ by positivity)
         exact fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w i) _
       _ ≤ _ := by
         rw [prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
         exact pow_le_pow_of_le_one (norm_nonneg w) hw hdeg

/-- The projective denominator is globally at least one on the real slice.
Consequently division by it preserves the Taylor remainder estimate. -/
theorem projectiveJet_approximation {n d q : ℕ} (x : Fin n → ℝ) (U : ChartFrame n)
    (p : MvPolynomial (Fin n) ℝ) :
    let a := rationalDenominator d x U
    let N := affinePullback x U p
    let j := quotientJetEquiv (q := q) _ (rationalDenominator_unit d x U) (finiteJet n q (N : MvPowerSeries _ ℝ))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Fin n → ℝ, ‖w‖ ≤ 1 →
      |eval (x+U w) p / (1+∑ i, (x+U w) i^2)^d - eval w j.val| ≤ C*‖w‖^(q+1) := by
  intro a N j
  let rem := N-a*j.val
  refine ⟨∑ e ∈ rem.support, |rem.coeff e|, sum_nonneg (fun _ _ ↦ abs_nonneg _),?_⟩
  intro w hw
  let D := (1+∑ i, (x+U w) i^2)^d
  have hsum : 0 ≤ ∑ i : Fin n, ((x + U w) i) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : 1 ≤ D := one_le_pow₀ (by linarith : 1 ≤ 1 + ∑ i : Fin n, ((x + U w) i) ^ 2)
  have ha : eval w a = D := by simp [a,rationalDenominator,eval_affinePullback,D]
  have hv : eval (x+U w) p / D - eval w j.val = eval w rem / D := by
    rw [show eval w rem = eval (x+U w) p-D*eval w j.val by
      change eval w (N - a * j.val) = _
      rw [map_sub, map_mul, ha, eval_affinePullback]]
    field_simp [show D ≠ 0 by linarith]
  rw [hv, abs_div, abs_of_nonneg (zero_le_one.trans hD)]
  apply (div_le_self (abs_nonneg _) hD).trans
  apply eval_le_of_vanishing_jet _ hw
  intro e he
  exact quotientJet_residual_coeff a N (rationalDenominator_unit d x U) he

end OptimalConvergenceRates.AverageCase.Kostlan
