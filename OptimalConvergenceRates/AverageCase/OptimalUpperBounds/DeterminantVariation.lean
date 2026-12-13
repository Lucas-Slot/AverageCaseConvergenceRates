import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BoundedCramer

/-! A polynomial modulus for the determinant in a bounded coefficient box. -/

noncomputable section
open Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_product_variation {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    {K e : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e)
    (hf : ∀ i, |f i| ≤ K) (hg : ∀ i, |g i| ≤ K) (hd : ∀ i, |f i-g i| ≤ e) :
    |∏ i ∈ s, f i-∏ i ∈ s, g i| ≤ (s.card:ℝ)*K^s.card*e := by
  have hK₀ := zero_le_one.trans hK
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let F := ∏ i ∈ s, f i
    let G := ∏ i ∈ s, g i
    have hG : |G| ≤ K^s.card := by
      rw [show |G|=∏ i ∈ s, |g i| from Finset.abs_prod ..]
      simpa using prod_le_prod₀ (s := s) (fun i _ ↦ abs_nonneg (g i)) (fun i _ ↦ hg i)
    simp only [prod_insert ha,card_insert_of_notMem ha,Nat.cast_succ,pow_succ]
    change |f a*F-g a*G| ≤ _
    rw [show f a*F-g a*G=f a*(F-G)+(f a-g a)*G by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (hf a) ih (abs_nonneg _) hK₀
    have h₂ := mul_le_mul (hd a) hG (abs_nonneg _) he
    have h₃ := mul_le_mul_of_nonneg_right hK (mul_nonneg he (pow_nonneg hK₀ s.card))
    change |f a| * |F-G| ≤ _ at h₁
    nlinarith only [h₁,h₂,h₃]

theorem determinant_variation {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {K e : ℝ} (hK : 1 ≤ K) (he : 0 ≤ e) (hA : ∀ i j, |A i j| ≤ K)
    (hB : ∀ i j, |B i j| ≤ K) (hd : ∀ i j, |A i j-B i j| ≤ e) :
    |A.det-B.det| ≤ (Fintype.card (Equiv.Perm (Fin n)):ℝ)*(n:ℝ)*K^n*e := by
  rw [Matrix.det_apply,Matrix.det_apply,← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((n:ℝ)*K^n*e) := by
          apply sum_le_sum
          intro σ _
          have H := finite_product_variation univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)
            hK he (fun i ↦ hA ..) (fun i ↦ hB ..) (fun i ↦ hd ..)
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
          · simpa [hs] using H
          · rw [← smul_sub,hs]
            simpa [abs_sub_comm (∏ i, B (σ i) i) (∏ i, A (σ i) i)] using H
       _ = _ := by simp [mul_assoc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
