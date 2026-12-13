import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactTiltJets
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The exact soft chart is a scalar perturbation of the linear coordinates.
Only the top homogeneous denominator component is discarded by truncation. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem truncated_coordinate_product {n q : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ q)
    (i : Fin n) : MvPowerSeries.truncTotal (q+1) ((p*X i : MvPolynomial _ ℝ) : MvPowerSeries _ ℝ) =
      (p-homogeneousComponent q p)*X i := by
  apply MvPolynomial.ext
  intro m
  rw [MvPowerSeries.coeff_truncTotal_eq_ite,MvPolynomial.coeff_coe,coeff_mul_X',coeff_mul_X']
  by_cases hi : i ∈ m.support
  · have hs : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by
      have hh := Finsupp.mem_support_iff.mp hi; omega)
    let e := m-Finsupp.single i 1
    have hdeg : e.degree+1=m.degree := by
      have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le hs
      simpa only [map_add,Finsupp.degree_single] using congrArg Finsupp.degree he
    simp only [if_pos hi,coeff_sub,coeff_homogeneousComponent]
    change (if m.degree < q+1 then p.coeff e else 0) = p.coeff e-(if e.degree=q then p.coeff e else 0)
    by_cases h : m.degree < q+1
    · simp [h,show e.degree ≠ q by omega]
    · by_cases he : e.degree=q
      · simp [h,he]
      · have hz : p.coeff e=0 := coeff_eq_zero_of_totalDegree_lt (by
          change p.totalDegree < e.degree
          omega)
        simp [h,hz]
  · simp [hi]

theorem rationalDenominator_degree {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (U : ChartFrame n) :
    (rationalDenominator d x U).totalDegree ≤ 2*d := by
  let p : MvPolynomial (Fin n) ℝ := 1+∑ j, (X j)^2
  have hp : p.totalDegree ≤ 2 := by
    refine (totalDegree_add ..).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow ..).trans (by simp)
  apply (affinePullback_degree x U (p^d)).trans ((totalDegree_pow ..).trans _)
  nlinarith [Nat.mul_le_mul_right d hp]

set_option maxHeartbeats 900000 in
theorem exactTiltCoordinate_ratio {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i : Fin n) (w : Fin n → ℝ) :
    let D := rationalDenominator d x U
    exactTiltCoordinate hd x U i w = w i*(1-eval w (homogeneousComponent (2*d) D)/eval w D) := by
  intro D
  have hD : 0 < eval w D := by
    simp only [D,rationalDenominator,eval_affinePullback,map_pow,map_add,map_one,map_sum,eval_X]
    positivity
  have hpoly : (jetMul (D : MvPowerSeries _ ℝ) (linearTiltJet hd i)).val =
      (D-homogeneousComponent (2*d) D)*X i := by
    rw [jetMul_apply]
    change MvPowerSeries.truncTotal (2*d+1) ((D:MvPowerSeries (Fin n) ℝ)*((X i : MvPolynomial (Fin n) ℝ):MvPowerSeries (Fin n) ℝ)) = _
    rw [← MvPolynomial.coe_mul]
    exact truncated_coordinate_product D (rationalDenominator_degree ..) i
  rw [exactTiltCoordinate_formula]
  change eval w (jetMul (D:MvPowerSeries _ ℝ) (linearTiltJet hd i)).val/eval w D=_
  rw [hpoly,map_mul,map_sub,eval_X]
  field_simp [hD.ne']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
