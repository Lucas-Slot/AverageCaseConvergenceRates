import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinTruncation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CutoffPolynomialBounds

/-! Polynomial cutoffs for the number of factors, radial scales, separation
and shell weights. The allowed physical factor amplitude grows exponentially
in the truncation order. -/

noncomputable section

open Real
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem abs_log_le_quarticShellTruncation (h : ℕ) (r : ℝ) :
    |log r| ≤ (quarticShellTruncation h r : ℝ) := by
  let d := -log (3/4:ℝ)
  have hd : 0 < d := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have hd₁ : d ≤ 1 := by
    calc -log (3/4:ℝ) = log ((3/4:ℝ)⁻¹) := (Real.log_inv _).symm
         _ ≤ (3/4:ℝ)⁻¹-1 := Real.log_le_sub_one_of_pos (by norm_num)
         _ ≤ _ := by norm_num
  have hn : (1:ℝ) ≤ ((34+5*h:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 34+5*h)
  calc |log r| ≤ ((34+5*h:ℕ):ℝ)*|log r| := le_mul_of_one_le_left (abs_nonneg _) hn
       _ ≤ ((34+5*h:ℕ):ℝ)*|log r|/d := le_div_self (by positivity) hd hd₁
       _ ≤ _ := Nat.le_ceil _

def sharpShellCost (h u k : ℕ) (D E C G A v L shellLog radiusLog : ℝ) : ℝ :=
  D+5*((((3+h)+1:ℕ):ℝ)/v)*(1+2*((shellLog+log C)/log 2))^2*(C+2*G)*
    (A*(1+radiusLog)^2+E*(16*L)^12*(1+radiusLog)+A*((k+2:ℝ)^u*(1+radiusLog)^2))

theorem sharpShellCost_mono (h u k : ℕ) {D E C G A v L s t : ℝ} (hE : 0 ≤ E) (hC : 1 ≤ C)
    (hG : 1 ≤ G) (hA : 1 ≤ A) (hv : 0 < v) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsk : s ≤ k) (htk : t ≤ k) :
    sharpShellCost h u k D E C G A v L s t ≤ sharpShellCost h u k D E C G A v L k k := by
  have hc := zero_le_one.trans hC
  have hg := zero_le_one.trans hG
  have ha := zero_le_one.trans hA
  have hl := log_nonneg hC
  dsimp only [sharpShellCost]
  gcongr

theorem sharp_shell_budget_functions (h u : ℕ) {B τ ε γ D E C G A v : ℝ}
    (hB : 1 ≤ B) (hτ : 0 < τ) (hε : 0 < ε) (hγ : 0 < γ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hC : 1 ≤ C) (hG : 1 ≤ G) (hA : 1 ≤ A) (hv : 0 < v) :
    ∃ (T : ℝ) (p : ℕ) (S V : ℕ → ℝ) (N : ℕ → ℕ), 1 ≤ T ∧ ∀ k : ℕ,
      let L := A*(k+2:ℝ)^u
      1 ≤ S k ∧ τ⁻¹ ≤ S k ∧ 2/S k ≤ 1 ∧ 2/S k ≤ ε ∧ 800*L^2*(2/S k) ≤ γ ∧
      B ≤ V k ∧ L*9^(k+4) ≤ V k ∧ 3+h+7 ≤ N k ∧
      327+(2+(2*(8*(k+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N k ∧
      (N k:ℝ)*V k ≤ exp (T*(k+2:ℝ)^p) ∧ S k ≤ T*(k+2:ℝ)^p ∧
      (1+(k:ℝ)/log 2)*sharpShellCost h u k D E C G A v L k k ≤ T*(k+2:ℝ)^p := by
  let L (k : ℕ) := A*(k+2:ℝ)^u
  let S (k : ℕ) := max 2 (max τ⁻¹ (max (2/ε) (1600*(L k)^2/γ)))
  let V (k : ℕ) := max B (L k*9^(k+4))
  let N (k : ℕ) := 327+(2+(2*(8*(k+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2)+(3+h+7)
  let expo (k : ℕ) := (N k:ℝ)*max B (L k)+((k:ℝ)+4)*9
  let weight (k : ℕ) := (1+(k:ℝ)/log 2)*sharpShellCost h u k D E C G A v (L k) k k
  have hkpol : CutoffPolynomialBound id (fun k : ℕ ↦ (k:ℝ)) := by
    refine ⟨1,1,zero_lt_one,?_⟩
    intro k; simp [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k)]
  have hLp : CutoffPolynomialBound id L := (CutoffPolynomialBound.const _ A).mul ((CutoffPolynomialBound.degree id).pow u)
  have hSp : CutoffPolynomialBound id S := by
    dsimp only [S,div_eq_mul_inv]
    repeat' first | exact hLp | apply CutoffPolynomialBound.const | apply CutoffPolynomialBound.max |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow
  have hNp : CutoffPolynomialBound id (fun k ↦ (N k:ℝ)) := by
    dsimp only [N]
    push_cast
    repeat' first | exact hkpol | apply CutoffPolynomialBound.const |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow
  have hEp : CutoffPolynomialBound id expo := (hNp.mul ((CutoffPolynomialBound.const _ B).max hLp)).add
    ((hkpol.add (CutoffPolynomialBound.const _ 4)).mul (CutoffPolynomialBound.const _ 9))
  have hWp : CutoffPolynomialBound id weight := by
    dsimp only [weight,sharpShellCost,div_eq_mul_inv]
    repeat' first | exact hLp | exact hkpol | exact CutoffPolynomialBound.degree id | apply CutoffPolynomialBound.const |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow
  obtain ⟨T,p,hT,all⟩ := hSp.max (hEp.max hWp)
  refine ⟨max 1 T,p,S,V,N,le_max_left ..,?_⟩
  intro k len
  have hL : 0 ≤ L k := mul_nonneg (zero_le_one.trans hA) (by positivity)
  have hbound : max (S k) (max (expo k) (weight k)) ≤ max 1 T*(k+2:ℝ)^p :=
    ((le_abs_self _).trans (all k)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hs : 2 ≤ S k := le_max_left ..
  have hs₀ : 0 < S k := lt_of_lt_of_le (by norm_num) hs
  have hsε : 2/ε ≤ S k := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hsγ : 1600*(L k)^2/γ ≤ S k := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hmax := le_max_right B (L k)
  have hB₀ := zero_le_one.trans hB
  have h₉ : (1:ℝ) ≤ 9^(k+4) := one_le_pow₀ (by norm_num)
  have hV : V k ≤ max B (L k)*9^(k+4) := max_le
    ((le_max_left ..).trans (le_mul_of_one_le_right (hB₀.trans (le_max_left ..)) h₉))
    (mul_le_mul_of_nonneg_right hmax (by positivity))
  have hn : 0 ≤ (N k:ℝ)*max B (L k) := mul_nonneg (Nat.cast_nonneg _) (hB₀.trans (le_max_left ..))
  have hpow : (9:ℝ)^(k+4) ≤ exp (((k:ℝ)+4)*9) := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=4),← Nat.cast_add,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  have he : (N k:ℝ)*V k ≤ exp (expo k) := by
    calc _ ≤ (N k:ℝ)*(max B (L k)*9^(k+4)) := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
         _ = ((N k:ℝ)*max B (L k))*9^(k+4) := (mul_assoc ..).symm
         _ ≤ exp ((N k:ℝ)*max B (L k))*exp (((k:ℝ)+4)*9) :=
            mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hpow (by positivity) (exp_pos _).le
         _ = _ := (Real.exp_add ..).symm
  refine ⟨(by norm_num : (1:ℝ) ≤ 2).trans hs,((le_max_left ..).trans (le_max_right ..)),(div_le_one hs₀).mpr hs,
    (div_le_iff₀ hs₀).mpr (by linarith only [(div_le_iff₀ hε).mp hsε]),?_,le_max_left ..,le_max_right ..,
    by dsimp only [N]; omega,by dsimp only [N]; omega,he.trans (exp_le_exp.mpr ((le_max_left ..).trans ((le_max_right ..).trans hbound))),
    (le_max_left ..).trans hbound,(le_max_right ..).trans ((le_max_right ..).trans hbound)⟩
  calc 800*len^2*(2/S k) = (1600*(L k)^2)/(S k) := by dsimp only [len,L]; ring
       _ ≤ _ := (div_le_iff₀ hs₀).mpr (by linarith only [(div_le_iff₀ hγ).mp hsγ])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
