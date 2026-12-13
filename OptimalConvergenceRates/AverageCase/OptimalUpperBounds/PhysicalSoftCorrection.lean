import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalDenominatorCoefficients

/-! On a physical tangent the degree-four correction from pure soft rows
uses only degrees one through three. Its size follows from their original
flag windows, uniformly in the untested pure fourth. -/

noncomputable section

open Polynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem soft_flag_line_coeff {n : ℕ} (e : Fin 2 ↪ Fin n) (v : Fin n → ℝ)
    (g : Fin 2 → ℝ) (q : Fin 12 → ℝ) (k : ℕ) :
    (realParabolaPolynomial v 0 (MvPolynomial.rename e (softFlagPolynomial g q))).coeff k=
      (∑ i, if k=1 then g i*v (e i) else 0)+
      ∑ i, if k=binaryJetDegree i then q i*v (e 0)^(binaryJetPowers i).1*v (e 1)^(binaryJetPowers i).2 else 0 := by
  let L := realParabolaPolynomial v 0
  have hX (i : Fin 2) : L (MvPolynomial.X (e i))=C (v (e i))*X := by
    change MvPolynomial.eval₂Hom C _ (MvPolynomial.X _)=_
    rw [MvPolynomial.eval₂Hom_X']
    simp only [Pi.zero_apply,map_zero,mul_zero,add_zero]
    exact mul_comm _ _
  have hC (a : ℝ) : L (MvPolynomial.C a)=C a := by simp [L,realParabolaPolynomial]
  have h₁ (i : Fin 2) : L (MvPolynomial.rename e (MvPolynomial.C (g i)*MvPolynomial.X i))=
      C (g i*v (e i))*X := by simp only [map_mul,MvPolynomial.rename_C,MvPolynomial.rename_X,hC,hX]; ring
  have h₂ (i : Fin 12) : L (MvPolynomial.rename e (MvPolynomial.C (q i)*rawBinaryPolynomial i))=
      C (q i*v (e 0)^(binaryJetPowers i).1*v (e 1)^(binaryJetPowers i).2)*X^binaryJetDegree i := by
    simp only [rawBinaryPolynomial,map_mul,map_pow,MvPolynomial.rename_C,MvPolynomial.rename_X,hX,hC,binaryJetDegree,pow_add,mul_pow]
    ring
  change (L (MvPolynomial.rename e (softFlagPolynomial g q))).coeff k=_
  simp only [softFlagPolynomial,map_add,map_sum,coeff_add,finsetSum_coeff]
  simp only [h₁,h₂,coeff_C_mul_X,coeff_C_mul_X_pow]

theorem soft_flag_lower_coeff_bound {n : ℕ} (e : Fin 2 ↪ Fin n) (v : Fin n → ℝ)
    (g : Fin 2 → ℝ) (q : Fin 12 → ℝ) {k : ℕ} (hk : k ≤ 3) {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    (hv : ∀ i, |v (e i)| ≤ T) (hg : ∀ i, |g i| ≤ B) (hq : ∀ i, binaryJetDegree i ≤ 3 → |q i| ≤ B) :
    |(realParabolaPolynomial v 0 (MvPolynomial.rename e (softFlagPolynomial g q))).coeff k| ≤ 14*B*T^3 := by
  rw [soft_flag_line_coeff]
  have hT₀ := zero_le_one.trans hT
  have hT₃ : T ≤ T^3 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 3)
  let A := B*T^3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ (i : Fin 2) : |if k=1 then g i*v (e i) else 0| ≤ A := by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hg _) ((hv i).trans hT₃) (abs_nonneg _) hB
    · simpa only [abs_zero] using hA
  have h₂ (i : Fin 12) : |if k=binaryJetDegree i then q i*v (e 0)^(binaryJetPowers i).1*v (e 1)^(binaryJetPowers i).2 else 0| ≤ A := by
    split_ifs with he
    · have hdeg := he ▸ hk
      simp only [abs_mul,abs_pow]
      calc _ ≤ B*T^(binaryJetPowers i).1*T^(binaryJetPowers i).2 := by gcongr; exacts [hq i hdeg,hv 0,hv 1]
           _ = B*T^binaryJetDegree i := by rw [binaryJetDegree,pow_add,mul_assoc]
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hdeg) hB
    · simpa only [abs_zero] using hA
  apply (abs_add_le ..).trans
  apply (add_le_add (Finset.abs_sum_le_sum_abs ..) (Finset.abs_sum_le_sum_abs ..)).trans
  apply (add_le_add (sum_le_sum (fun i _ ↦ h₁ i)) (sum_le_sum (fun i _ ↦ h₂ i))).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,A]
  linarith

theorem physical_pure_correction_bound {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (U : ChartFrame n)
    (e : Fin 2 ↪ Fin n) (v : Fin n → ℝ) (g : Fin 2 → ℝ) (q : Fin 12 → ℝ) {T B K : ℝ}
    (hT : 1 ≤ T) (hB : 0 ≤ B) (hK : ‖U v‖ ≤ K) (hv : ∀ i, |v (e i)| ≤ T)
    (hg : ∀ i, |g i| ≤ B) (hq : ∀ i, binaryJetDegree i ≤ 3 → |q i| ≤ B) :
    let D := realParabolaPolynomial v 0 (rationalDenominator d p U)
    let L := realParabolaPolynomial v 0 (MvPolynomial.rename e (softFlagPolynomial g q))
    |(if d=2 then -(D.coeff 2*L.coeff 3+D.coeff 3*L.coeff 2+D.coeff 4*L.coeff 1)/D.coeff 0 else 0 : ℝ)| ≤
      3*(2+2*(n:ℝ)*K^2)^d*(14*B*T^3) := by
  intro D L
  let A := (2+2*(n:ℝ)*K^2)^d
  let W := 14*B*T^3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  by_cases hd : d=2
  · rw [if_pos hd,neg_div,abs_neg]
    have hc (i k : ℕ) (hk : k ≤ 3) : |D.coeff i/D.coeff 0*L.coeff k| ≤ A*W := by
      rw [abs_mul]
      exact mul_le_mul (physical_denominator_coeff_bound d p U v hK i)
        (soft_flag_lower_coeff_bound e v g q hk hT hB hv hg hq) (abs_nonneg _) hA
    rw [show (D.coeff 2*L.coeff 3+D.coeff 3*L.coeff 2+D.coeff 4*L.coeff 1)/D.coeff 0=
        D.coeff 2/D.coeff 0*L.coeff 3+D.coeff 3/D.coeff 0*L.coeff 2+D.coeff 4/D.coeff 0*L.coeff 1 by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    linarith only [hc 2 3 le_rfl,hc 3 2 (by decide),hc 4 1 (by decide)]
  · rw [if_neg hd,abs_zero]
    change 0 ≤ 3*A*W
    positivity

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
