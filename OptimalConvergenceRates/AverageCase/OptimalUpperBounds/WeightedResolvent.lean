import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerResolvent

/-! The canonical Neumann series for a contraction in a second, equivalent
norm. The inverse estimate in that norm is independent of the equivalence constant. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem weighted_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : E → ℝ) (hcont : Continuous W) (hzero : W 0=0) (hneg : ∀ x, W (-x)=W x)
    (hadd : ∀ x y, W (x+y) ≤ W x+W y) {K : ℝ} (hK : 0 ≤ K)
    (hlo : ∀ x, ‖x‖ ≤ W x) (hhi : ∀ x, W x ≤ K*‖x‖) (D : E →L[ℝ] E)
    (hD : ∀ x, W (D x) ≤ (1/2)*W x) :
    (1+D)*neumannResolvent D=1 ∧ neumannResolvent D*(1+D)=1 ∧ ∀ x, W (neumannResolvent D x) ≤ 2*W x := by
  let T := -D
  have ht (x : E) : W (T x) ≤ (1/2)*W x := (hneg (D x)).le.trans (hD x)
  have hpow (k : ℕ) (x : E) : W ((T^k) x) ≤ (1/2:ℝ)^k*W x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ']
      exact (ht _).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have h_op (k : ℕ) : ‖T^k‖ ≤ K*(1/2:ℝ)^k := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    exact (hlo _).trans ((hpow k x).trans ((mul_le_mul_of_nonneg_left (hhi x) (by positivity)).trans_eq (by ring)))
  have hgeom : Summable (fun k : ℕ ↦ (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun k : ℕ ↦ T^k) := Summable.of_norm_bounded (hgeom.mul_left K) h_op
  let J := neumannResolvent D
  refine ⟨?_,?_,?_⟩
  · simpa only [T,neumannResolvent,sub_neg_eq_add] using hs.one_sub_mul_tsum_pow
  · simpa only [T,neumannResolvent,sub_neg_eq_add] using hs.tsum_pow_mul_one_sub
  intro x
  have hx : 0 ≤ W x := (norm_nonneg _).trans (hlo x)
  let A := ContinuousLinearMap.apply ℝ E x
  have hsum : HasSum (fun k : ℕ ↦ (T^k) x) (J x) := A.hasSum hs.hasSum
  have hh (n : ℕ) : W (∑ k ∈ range n, (T^k) x) ≤ ∑ k ∈ range n, ((1/2:ℝ)^k*W x) := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      exact (hadd ..).trans (add_le_add ih (hpow n x))
  have ht' := (hgeom.mul_right (W x)).hasSum.tendsto_sum_nat
  rw [hgeom.tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht'
  norm_num at ht'
  exact le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hsum.tendsto_sum_nat) ht' hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
