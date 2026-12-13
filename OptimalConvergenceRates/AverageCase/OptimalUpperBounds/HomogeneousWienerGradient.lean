import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientSeries
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorRows

/-! Value and gradient estimates for each homogeneous binary row. -/

noncomputable section
open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem homogeneousWiener_sum (k : ℕ) (q : ℝ[X]) :
    homogeneousWiener k q = ∑ i ∈ q.support, q.coeff i • seriesMonomial (i,k-i) := by
  calc _ = homogeneousWiener k (∑ i ∈ q.support, monomial i (q.coeff i)) := congrArg _ q.as_sum_support
       _ = _ := by simp

def homogeneousGradient (k : ℕ) (q : ℝ[X]) : WienerPair :=
  ∑ i ∈ q.support, monomialGradient (i,k-i) (q.coeff i)

theorem homogeneousWiener_estimate (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i, ‖q.coeff i‖ ≤ B) :
    ‖homogeneousWiener k q‖ ≤ (k+1:ℝ)*B ∧ ‖homogeneousGradient k q‖ ≤ (k+1:ℝ)*k*B := by
  have hc : (q.support.card:ℝ) ≤ (k+1:ℝ) := by
    exact_mod_cast (Finset.card_le_card (q.supp_subset_range (Nat.lt_succ_of_le hq))).trans_eq (card_range _)
  constructor
  · rw [homogeneousWiener_sum]
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _i ∈ q.support, B := sum_le_sum fun i _ ↦ by simpa [norm_smul] using hb i
         _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hB
  · apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _i ∈ q.support, (k:ℝ)*B := by
          apply sum_le_sum
          intro i hi
          have hik := (le_natDegree_of_mem_supp _ hi).trans hq
          have hh := monomialGradient_norm (i,k-i) (q.coeff i)
          rw [show ((i,k-i):ℕ × ℕ).1=i from rfl,show ((i,k-i):ℕ × ℕ).2=k-i from rfl,
            ← Nat.cast_add, Nat.add_sub_of_le hik] at hh
          exact hh.trans ((mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg _)).trans_eq (mul_comm ..))
         _ ≤ _ := by simpa [nsmul_eq_mul,mul_assoc] using mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg k) hB)

theorem homogeneousWiener_gradient (k : ℕ) (q : ℝ[X]) :
    HasWienerGradient (wienerEval (homogeneousWiener k q)) (homogeneousGradient k q) := by
  let F (i : q.support) := q.coeff i.val • seriesMonomial (i.val,k-i.val)
  let G (i : q.support) := monomialGradient (i.val,k-i.val) (q.coeff i.val)
  have hh := HasWienerGradient.tsum (F := F) (G := G) (hasSum_fintype _).summable (hasSum_fintype _).summable
    (fun i ↦ wiener_monomial_gradient (i.val,k-i.val) (q.coeff i.val))
  rw [tsum_fintype,tsum_fintype] at hh
  have hF : ∑ i, F i = ∑ i ∈ q.support, q.coeff i • seriesMonomial (i,k-i) := Finset.sum_coe_sort q.support (fun i : ℕ ↦ q.coeff i • seriesMonomial (i,k-i))
  have hG : ∑ i, G i = homogeneousGradient k q := Finset.sum_coe_sort q.support (fun i : ℕ ↦ monomialGradient (i,k-i) (q.coeff i))
  rw [hF,hG,← homogeneousWiener_sum] at hh
  exact hh

theorem homogeneousWiener_low {k : ℕ} (hk : k ≤ 4) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    wienerLow (homogeneousWiener k q)=homogeneousWiener k q := by
  rw [homogeneousWiener_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  have hh := (le_natDegree_of_mem_supp _ hi).trans hq
  simp [map_smul,wienerLow,wienerLowColumn,Nat.add_sub_of_le hh,hk]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
