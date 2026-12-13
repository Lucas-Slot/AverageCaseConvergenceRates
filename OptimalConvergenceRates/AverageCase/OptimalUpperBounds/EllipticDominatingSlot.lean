import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AngularSeparationRadii
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAngularFlow

/-! Selection of the homogeneous angular generator from the actual
four angular rows. A single fixed finite set of radii works for all
relative sizes of the four rows, including zero components. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def angularPolynomialAt (T : ℝ) (q : Fin 4 → ℝ[X]) (i : Fin 4) :=
  C (T^i.val/T^3)*q i

def angularSeriesAt (T : ℝ) (q : Fin 4 → ℝ[X]) :=
  ∑ i, homogeneousWiener (i.val+1) (angularPolynomialAt T q i)

theorem elliptic_dominating_slot {M K B : ℝ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i) (hne : ∃ i, 0 < s i) (q : Fin 4 → ℝ[X])
    (hd : ∀ i, (q i).natDegree ≤ i.val+1) (hval : ∀ i, s i ≤ ‖circleEval (q i)‖)
    (hc : ∀ i k, |(q i).coeff k| ≤ B*s i) :
    ∃ n : Fin 17, let T := angularRadiusGrid M K n
      M ≤ T ∧ T ≤ angularRadiusGrid M K 16 ∧ ∃ i : Fin 4,
      let h := s i*T^i.val/T^3
      let g := angularPolynomialAt T q i
      0 < h ∧ (∀ k, s k/(angularRadiusGrid M K 16)^3 ≤ h) ∧ s 3 ≤ h ∧
        g.natDegree ≤ i.val+1 ∧ h ≤ ‖circleEval g‖ ∧ (∀ k, |g.coeff k| ≤ B*h) ∧
        ‖angularSeriesAt T q-homogeneousWiener (i.val+1) g‖ ≤ (20*B/K)*h := by
  obtain ⟨n,hT,hmax,i,hi,hsep,hgain⟩ := angular_dominating_radius hM hK s hs hne
  let T := angularRadiusGrid M K n
  let w (k : Fin 4) := T^k.val/T^3
  let h := s i*T^i.val/T^3
  have ht : 0 < T := zero_lt_one.trans_le (hM.trans hT)
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hw (k : Fin 4) : 0 < w k := by dsimp [w]; positivity
  have ha (k : Fin 4) : (angularPolynomialAt T q k).natDegree ≤ k.val+1 :=
    (natDegree_C_mul_le ..).trans (hd k)
  have hh : 0 < h := by dsimp [h]; positivity
  have hcoef (k : Fin 4) (m : ℕ) : |(angularPolynomialAt T q k).coeff m| ≤ B*(s k*T^k.val/T^3) := by
    change |(C (w k)*q k).coeff m| ≤ _
    rw [coeff_C_mul,abs_mul,abs_of_pos (hw k)]
    exact (mul_le_mul_of_nonneg_left (hc k m) (hw k).le).trans_eq (by dsimp only [w]; ring)
  have h₄ : s 3 ≤ h := by
    have H : s 3*T^(3:Fin 4).val/T^3=s 3 := by change s 3*T^3/T^3=s 3; field_simp
    by_cases he : (3:Fin 4)=i
    · change s 3 ≤ s i*T^i.val/T^3
      rw [←he,H]
    · rw [←H]
      exact (le_mul_of_one_le_left (by positivity [hs (3:Fin 4)]) hK).trans (hsep 3 he).le
  refine ⟨n,hT,hmax,i,hh,hgain,h₄,ha i,?_,hcoef i,?_⟩
  · change h ≤ ‖circleEval (C (w i)*q i)‖
    rw [map_mul,circleEval_C,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i).le]
    exact (show h=w i*s i by dsimp only [h,w]; ring).le.trans (mul_le_mul_of_nonneg_left (hval i) (hw i).le)
  · let row (k : Fin 4) := homogeneousWiener (k.val+1) (angularPolynomialAt T q k)
    have H (k : Fin 4) (hki : k ≠ i) : ‖row k‖ ≤ 5*B*(h/K) := by
      have hks : s k*T^k.val/T^3 ≤ h/K := (le_div_iff₀ hk).mpr (by simpa only [mul_comm K] using (hsep k hki).le)
      have hd' : ((k.val+1:ℕ):ℝ)+1 ≤ 5 := by exact_mod_cast (show k.val+1+1 ≤ 5 by omega)
      have hks₀ : 0 ≤ s k*T^k.val/T^3 := by positivity [hs k]
      exact ((homogeneousWiener_estimate _ _ (ha k) (mul_nonneg hB hks₀) (hcoef k)).1).trans
        ((mul_le_mul hd' (mul_le_mul_of_nonneg_left hks hB) (mul_nonneg hB hks₀) (by norm_num)).trans_eq (by ring))
    change ‖(∑ k, row k)-row i‖ ≤ _
    rw [←sum_erase_add univ row (mem_univ i),add_sub_cancel_right]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g := fun _ ↦ 5*B*(h/K)) (fun k hk ↦ H k (mem_erase.mp hk).1)).trans
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    have hp : 0 ≤ B*(h/K) := by positivity
    nlinarith only [hp,show 20*B/K*h=20*(B*(h/K)) by ring]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
