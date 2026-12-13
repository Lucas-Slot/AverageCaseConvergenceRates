import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-! A fixed finite grid separates one of the four homogeneous angular
pieces. In logarithmic coordinates the four scores are affine with
distinct integer slopes. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem abs_fin_gap {N : ℕ} {a b : Fin N} (h : a ≠ b) : 1 ≤ |(a.val : ℝ)-b.val| := by
  rcases lt_or_gt_of_ne h with h'|h'
  · have hh : a.val+1 ≤ b.val := h'
    have hh' : (a.val : ℝ)+1 ≤ b.val := by exact_mod_cast hh
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : b.val+1 ≤ a.val := h'
    have hh' : (b.val : ℝ)+1 ≤ a.val := by exact_mod_cast hh
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem angular_grid_gap (I : Finset (Fin 4)) (hI : I.Nonempty) (a : Fin 4 → ℝ)
    (x w : ℝ) (hw : 0 ≤ w) :
    ∃ n : Fin 17, ∃ i ∈ I, ∀ k ∈ I, k ≠ i →
      a k+k.val*(x+n.val*(2*w+1))+w < a i+i.val*(x+n.val*(2*w+1)) := by
  classical
  let f (n : Fin 17) (i : Fin 4) := a i+(i.val : ℝ)*(x+n.val*(2*w+1))
  by_contra hn
  have bad (n : Fin 17) : ∃ p : Fin 4 × Fin 4, p.1 ≠ p.2 ∧ 0 ≤ f n p.1-f n p.2 ∧ f n p.1-f n p.2 ≤ w := by
    obtain ⟨i,hi,hmax⟩ := I.exists_max_image (f n) hI
    have H : ¬ ∀ k ∈ I, k ≠ i → f n k+w < f n i := fun H ↦ hn ⟨n,i,hi,H⟩
    push Not at H
    obtain ⟨k,hk,hki,hclose⟩ := H
    exact ⟨(i,k),hki.symm,sub_nonneg.mpr (hmax k hk),by linarith only [hclose]⟩
  choose p hp using bad
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp)
  have Hv := hp v
  rw [←he] at Hv
  let i := (p u).1
  let k := (p u).2
  have hdiff : |(f u i-f u k)-(f v i-f v k)| ≤ w :=
    abs_le.mpr ⟨by linarith only [(hp u).2.1,Hv.2.2],by linarith only [(hp u).2.2,Hv.2.1]⟩
  have heq : (f u i-f u k)-(f v i-f v k)=((i.val : ℝ)-k.val)*((u.val : ℝ)-v.val)*(2*w+1) := by
    dsimp only [f]; ring
  rw [heq,abs_mul,abs_mul,abs_of_pos (by linarith : 0 < 2*w+1)] at hdiff
  have lower := mul_le_mul (abs_fin_gap (hp u).1) (abs_fin_gap huv) zero_le_one (abs_nonneg _)
  have H := mul_le_mul_of_nonneg_right lower (by linarith : 0 ≤ 2*w+1)
  change 1*1*(2*w+1) ≤ |(i.val : ℝ)-k.val| *|(u.val : ℝ)-v.val| *(2*w+1) at H
  linarith

def angularRadiusGrid (M K : ℝ) (n : Fin 17) := Real.exp (Real.log M+n.val*(2*Real.log K+1))

theorem angular_dominating_radius {M K : ℝ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) (hne : ∃ i, 0 < s i) :
    ∃ n : Fin 17, let T := angularRadiusGrid M K n
      M ≤ T ∧ T ≤ angularRadiusGrid M K 16 ∧ ∃ i : Fin 4,
      0 < s i ∧ (∀ k ≠ i, K*(s k*T^k.val/T^3) < s i*T^i.val/T^3) ∧
        ∀ k, s k/(angularRadiusGrid M K 16)^3 ≤ s i*T^i.val/T^3 := by
  classical
  let I := univ.filter (fun i ↦ 0 < s i)
  have hI : I.Nonempty := by obtain ⟨i,hi⟩ := hne; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨n,i,hi,Hgap⟩ := angular_grid_gap I hI (fun i ↦ Real.log (s i)) (Real.log M) (Real.log K) (Real.log_nonneg hK)
  let T := angularRadiusGrid M K n
  let U := angularRadiusGrid M K 16
  have h₀ : 0 ≤ 2*Real.log K+1 := by linarith [Real.log_nonneg hK]
  have hT : M ≤ T := by
    rw [← Real.exp_log (zero_lt_one.trans_le hM)]
    apply Real.exp_le_exp.mpr
    change Real.log M ≤ Real.log M+(n.val : ℝ)*(2*Real.log K+1)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) h₀)
  have hU : T ≤ U := by
    apply Real.exp_le_exp.mpr
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ h₀
    exact_mod_cast (show n.val ≤ (16 : Fin 17).val by omega)
  have hT₁ := hM.trans hT
  have hT₀ := zero_lt_one.trans_le hT₁
  have hi₀ := (mem_filter.mp hi).2
  have hsep (k : Fin 4) (hk : k ≠ i) : K*(s k*T^k.val/T^3) < s i*T^i.val/T^3 := by
    by_cases hz : 0 < s k
    · have h := Hgap k (mem_filter.mpr ⟨mem_univ _,hz⟩) hk
      have hh := Real.exp_lt_exp.mpr h
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hz,Real.exp_log hi₀,
        Real.exp_log (zero_lt_one.trans_le hK),Real.exp_nat_mul,Real.exp_nat_mul] at hh
      rw [←mul_div_assoc]
      exact div_lt_div_of_pos_right (by simpa only [T,angularRadiusGrid,mul_comm,mul_left_comm,mul_assoc] using hh) (pow_pos hT₀ 3)
    · rw [le_antisymm (le_of_not_gt hz) (hs k),zero_mul,zero_div,mul_zero]
      positivity
  refine ⟨n,hT,hU,i,hi₀,hsep,?_⟩
  intro k
  have hlead : s k*T^k.val/T^3 ≤ s i*T^i.val/T^3 := by
    by_cases hk : k=i
    · rw [hk]
    · exact (le_mul_of_one_le_left (by positivity [hs k]) hK).trans (hsep k hk).le
  apply le_trans _ hlead
  apply (div_le_div_of_nonneg_left (hs k) (pow_pos hT₀ 3) (pow_le_pow_left₀ hT₀.le hU 3)).trans
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (hs k) (one_le_pow₀ hT₁)) (pow_pos hT₀ 3).le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
