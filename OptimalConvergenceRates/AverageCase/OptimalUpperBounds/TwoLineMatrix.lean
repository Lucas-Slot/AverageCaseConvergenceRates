import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeterminantVariation

/-! Division on the four-dimensional constrained source at two separated
shallow directions. The limiting determinant is independent of the two
angular shears. -/

noncomputable section
open Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def twoLineBase (c α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2*c,0,0,0; -α*c/2,2*c,0,0; 0,0,2*c,-β*c/2; 0,0,0,2*c]
def twoLineFirst (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-3*α^2/4,α,4,0; 0,0,3*α,4-α*β/4; 0,0,0,3*α; 0,0,0,0]
def twoLineSecond (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,0; 3*β,0,0,0; 4-α*β/4,3*β,0,0; 0,4,β,-3*β^2/4]

def twoLineMatrix (a b c α β : ℝ) := twoLineBase c α β + a • twoLineFirst α β + b • twoLineSecond α β

theorem twoLineBase_det (c α β : ℝ) : (twoLineBase c α β).det=16*c^4 := by
  norm_num [twoLineBase,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove,Matrix.det_unique]
  ring

theorem twoLine_entry_bounds {K c α β : ℝ} (hK : 1 ≤ K) (hc : |c| ≤ K) (hα : |α| ≤ K) (hβ : |β| ≤ K)
    (i j : Fin 4) : |twoLineBase c α β i j| ≤ 8*K^2 ∧ |twoLineFirst α β i j| ≤ 8*K^2 ∧
      |twoLineSecond α β i j| ≤ 8*K^2 := by
  have hK' := zero_le_one.trans hK
  have hk : K ≤ K^2 := by nlinarith only [mul_nonneg hK' (sub_nonneg.mpr hK)]
  have hαβ := mul_le_mul hα hβ (abs_nonneg _) hK'
  have hαc := mul_le_mul hα hc (abs_nonneg _) hK'
  have hβc := mul_le_mul hβ hc (abs_nonneg _) hK'
  have hα₂ := pow_le_pow_left₀ (abs_nonneg _) hα 2
  have hβ₂ := pow_le_pow_left₀ (abs_nonneg _) hβ 2
  have hmix : |4-α*β/4| ≤ 8*K^2 := by
    apply (abs_sub ..).trans
    rw [abs_div,abs_mul]
    norm_num
    nlinarith
  simp only [sq_abs] at hα₂ hβ₂
  fin_cases i <;> fin_cases j <;> simp [twoLineBase,twoLineFirst,twoLineSecond,abs_mul,abs_div,abs_pow,hmix] <;>
    repeat' apply And.intro
  all_goals nlinarith

theorem two_line_matrix_division {K κ : ℝ} (hK : 1 ≤ K) (hκ : 0 < κ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {a b c α β : ℝ}, 0 ≤ a → 0 ≤ b → a+b ≤ ε →
      κ ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K → ∀ v : Fin 4 → ℝ, (∀ i, |v i| ≤ 1) →
      ∃ w : Fin 4 → ℝ, twoLineMatrix a b c α β *ᵥ w=v ∧ ∀ i, |w i| ≤ C/κ^4 := by
  let B := 8*K^2
  let N := (Fintype.card (Equiv.Perm (Fin 4)):ℝ)
  let C := N*(2*B)^4
  let L := N*4*(2*B)^4*B
  have hK' := zero_lt_one.trans_le hK
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [one_le_pow₀ hK (n := 2)]
  have hB' := zero_lt_one.trans_le hB
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨min 1 (κ^4/L),C,lt_min zero_lt_one (div_pos (pow_pos hκ _) hL),hC,?_⟩
  intro a b c α β ha hb hsum hc hck hα hβ v hv
  let M := twoLineMatrix a b c α β
  let M₀ := twoLineBase c α β
  have hsum' := hsum.trans (min_le_left ..)
  have hc' := hκ.trans_le hc
  have h (i j : Fin 4) := twoLine_entry_bounds hK hck hα hβ i j
  have hdiff (i j : Fin 4) : |M i j-M₀ i j| ≤ B*(a+b) := by
    change |(M₀ i j+a*twoLineFirst α β i j+b*twoLineSecond α β i j)-M₀ i j| ≤ _
    rw [show (M₀ i j+_+_)-M₀ i j=a*twoLineFirst α β i j+b*twoLineSecond α β i j by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have h₁ := mul_le_mul_of_nonneg_left (h i j).2.1 ha
    have h₂ := mul_le_mul_of_nonneg_left (h i j).2.2 hb
    dsimp [B]; linarith
  have hM (i j : Fin 4) : |M i j| ≤ 2*B := by
    have H := abs_add_le (M i j-M₀ i j) (M₀ i j)
    rw [sub_add_cancel] at H
    exact H.trans ((add_le_add ((hdiff i j).trans (mul_le_of_le_one_right hB'.le hsum')) (h i j).1).trans_eq (by ring))
  have hB₂ : 1 ≤ 2*B := by linarith
  have hdet := determinant_variation M M₀ hB₂ (mul_nonneg hB'.le (add_nonneg ha hb)) hM
    (fun i j ↦ (h i j).1.trans (by change B ≤ 2*B; linarith)) hdiff
  have hh : |M.det-M₀.det| ≤ L*(a+b) := hdet.trans_eq (by dsimp [N,L]; norm_num; ring)
  have hsmall : L*(a+b) ≤ κ^4 := by rw [mul_comm]; exact (le_div_iff₀ hL).mp (hsum.trans (min_le_right ..))
  have hbound := (abs_le.mp (hh.trans hsmall)).1
  rw [show M₀.det=16*c^4 from twoLineBase_det ..] at hbound
  have hlow : κ^4 ≤ M.det := by linarith [pow_le_pow_left₀ hκ.le hc 4,pow_nonneg hκ.le 4]
  exact bounded_cramer_solution M hB₂ hM (pow_pos hκ _) (hlow.trans (le_abs_self _)) v hv

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
