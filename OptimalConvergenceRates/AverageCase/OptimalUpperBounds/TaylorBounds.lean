import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticCaps
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TaylorPolynomials

/-! Inner error and outer growth of the Taylor polynomials used in polynomial gluing. -/

noncomputable section

open Finset Metric MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem taylor_tail_bound {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} {b : E} (hs : HasSum a b) {M : ℝ} (hb : ∀ k, ‖a k‖ ≤ M*(1/2:ℝ)^k) (m : ℕ) :
    ‖b-∑ k ∈ range (m+1), a k‖ ≤ M*(1/2:ℝ)^m := by
  have he := hs.summable.sum_add_tsum_nat_add (m+1)
  rw [hs.tsum_eq] at he
  rw [show b-(∑ k ∈ range (m+1), a k) = ∑' k, a (k+(m+1)) from by rw [← he]; abel]
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (M*(1/2:ℝ)^(m+1))
  have ha : M*(1/2:ℝ)^(m+1)*(1-1/2:ℝ)⁻¹=M*(1/2:ℝ)^m := by rw [pow_succ]; ring
  apply (tsum_of_norm_bounded hg _).trans_eq ha
  intro k
  apply (hb _).trans_eq
  rw [pow_add]
  ring

private theorem taylor_sum_bound {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → E} {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (h : ∀ k, ‖a k‖ ≤ M*t^k) (m : ℕ) :
    ‖∑ k ∈ range (m+1), a k‖ ≤ M*(2*max 1 t)^m := by
  have hB : 1 ≤ max 1 t := le_max_left ..
  calc _ ≤ ∑ k ∈ range (m+1), ‖a k‖ := norm_sum_le ..
       _ ≤ ∑ _k ∈ range (m+1), M*(max 1 t)^m := by
         apply sum_le_sum
         intro k hk
         apply (h k).trans
         apply mul_le_mul_of_nonneg_left _ hM
         exact (pow_le_pow_left₀ ht (le_max_right ..) k).trans (pow_le_pow_right₀ hB (by have := mem_range.mp hk; omega))
       _ ≤ _ := by
         simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_pow]
         have hn : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast m.lt_two_pow_self
         calc _ ≤ 2^m*(M*(max 1 t)^m) := mul_le_mul_of_nonneg_right hn (by positivity)
              _ = _ := by ring

/-- Truncating a bounded holomorphic scalar function at the origin gives one real
polynomial that simultaneously controls inner error and global growth. -/
theorem exists_cap_truncation {n : ℕ} {f : (Fin n → ℂ) → ℂ} {R : NNReal} (hR : 0 < R)
    (ha : AnalyticAt ℂ f 0) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M) (m : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ m ∧ ∀ x : Fin n → ℝ,
      let z := fun i ↦ (x i:ℂ)
      (‖z‖ ≤ R/2 → |(f z).re-eval x P| ≤ M*(1/2:ℝ)^m) ∧
      |eval x P| ≤ M*(2*max 1 (‖z‖/R))^m := by
  obtain ⟨p,hp⟩ := ha
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  refine ⟨realTaylor p m,realTaylor_degree ..,?_⟩
  intro x
  let z := fun i ↦ (x i:ℂ)
  have H := directional_taylor_control hp hR hd hb z
  have hR' : 0 < (R:ℝ) := hR
  change (‖z‖ ≤ (R:ℝ)/2 → _) ∧ _
  rw [eval_realTaylor]
  constructor
  · intro hx
    apply (Complex.abs_re_le_norm (f z-∑ k ∈ range (m+1), p k fun _ ↦ z)).trans
    apply taylor_tail_bound (H.2 (by linarith)) _ m
    intro k
    exact (H.1 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hR').mpr (by linarith)) k) hM)
  · exact (Complex.abs_re_le_norm _).trans (taylor_sum_bound hM (by positivity) H.1 m)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
