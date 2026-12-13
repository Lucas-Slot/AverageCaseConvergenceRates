import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Integer amplitude, width, and shear ranges for the normalized quartic shells. -/

noncomputable section

open Finset

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- All integer grid representatives within the given real bound. -/
def quarticGridIndices (b : ℝ) : Finset ℤ := Icc (-⌊b⌋) ⌊b⌋

theorem mem_quarticGridIndices {k : ℤ} {b : ℝ} : k ∈ quarticGridIndices b ↔ |(k : ℝ)| ≤ b := by
  rw [quarticGridIndices,mem_Icc,abs_le]
  have h : -⌊b⌋ ≤ k ↔ -(k:ℝ) ≤ b := by
    rw [← Int.cast_neg,← Int.le_floor]
    omega
  constructor
  · intro ⟨hl,hu⟩
    exact ⟨by linarith only [h.mp hl], Int.le_floor.mp hu⟩
  · intro ⟨hl,hu⟩
    exact ⟨h.mpr (by linarith only [hl]), Int.le_floor.mpr hu⟩

theorem quarticGridIndices_card {b : ℝ} (hb : 0 ≤ b) :
    ((quarticGridIndices b).card : ℝ) ≤ 1+2*b := by
  have hf : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr hb
  have hc : ((quarticGridIndices b).card : ℤ) = ⌊b⌋+1-(-⌊b⌋) :=
    Int.card_Icc_of_le (-⌊b⌋) ⌊b⌋ (by omega)
  have hc' : ((quarticGridIndices b).card : ℝ) = (⌊b⌋:ℝ)+1-(-(⌊b⌋:ℝ)) := by exact_mod_cast hc
  linarith only [hc',Int.floor_le b]

/-- A finite range containing the dyadic scales between η/C and C. -/
def quarticScaleIndices (C η : ℝ) : Finset ℤ :=
  (quarticGridIndices ((|Real.log η|+Real.log C)/Real.log 2)).filter (fun k ↦ (2:ℝ)^k ≤ C)

theorem mem_quarticScaleIndices {C η : ℝ} {k : ℤ} (hC : 1 ≤ C) (hη : 0 < η)
    (hlo : η/C ≤ (2:ℝ)^k) (hhi : (2:ℝ)^k ≤ C) : k ∈ quarticScaleIndices C η := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := Real.log_le_log (div_pos hη hC') hlo
  have hhigh := Real.log_le_log (by positivity) hhi
  rw [Real.log_div hη.ne' hC'.ne',Real.log_zpow] at hlow
  rw [Real.log_zpow] at hhigh
  refine mem_filter.mpr ⟨mem_quarticGridIndices.mpr (abs_le.mpr ⟨?_,?_⟩),hhi⟩
  · rw [← neg_div,div_le_iff₀ h₂]
    linarith only [hlow,neg_le_abs (Real.log η)]
  · apply (le_div_iff₀ h₂).mpr
    linarith only [hhigh,abs_nonneg (Real.log η)]

theorem quarticScaleIndices_card {C η : ℝ} (hC : 1 ≤ C) :
    ((quarticScaleIndices C η).card : ℝ) ≤ 1+2*((|Real.log η|+Real.log C)/Real.log 2) := by
  have hf : (quarticScaleIndices C η).card ≤ (quarticGridIndices _).card := card_filter_le ..
  exact (Nat.cast_le.mpr hf).trans (quarticGridIndices_card (div_nonneg
    (add_nonneg (abs_nonneg _) (Real.log_nonneg hC)) (Real.log_pos (by norm_num)).le))

/-- Uniform index ranges for the actual retained amplitudes, widths and shears.
The same bound C works at every parent and shell radius. -/
theorem quartic_shell_index_ranges {A₀ G : ℝ} (hA₀ : 0 < A₀) (hG : 1 ≤ G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {l r a : ℝ}, 0 < l → 0 < r → (ha : 0 < a) → a ≤ 2*l → ∀ m n z : ℤ,
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      r/l/800 ≤ A → A ≤ A₀ → 1+j+|j*z| ≤ G → r/(a*j)/(Real.sqrt A*j^2) ≤ 1 →
      m ∈ quarticScaleIndices C (r/l) ∧ n ∈ quarticScaleIndices C (r/l) ∧
        z ∈ quarticGridIndices (G/j) := by
  let C := max 800 (max A₀ (max G (2*Real.sqrt A₀*G^2)))
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 800).trans (le_max_left ..)
  have hA' : A₀ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hG' : max G (2*Real.sqrt A₀*G^2) ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro l r a hl hr ha hal m n z A j hlo hhi he hratio
  have hη := div_pos hr hl
  have hA : 0 < A := by dsimp [A]; positivity
  have hj : 0 < j := by dsimp [j]; positivity
  have hjG : j ≤ G := by linarith only [he,abs_nonneg (j*(z:ℝ))]
  have hroot := Real.sqrt_pos.mpr hA
  have hscale : r/a ≤ Real.sqrt A*j^3 := by
    have h := (div_le_one (mul_pos hroot (sq_pos_of_pos hj))).mp hratio
    rw [← div_div] at h
    convert (div_le_iff₀ hj).mp h using 1 <;> ring
  have hη' : r/l ≤ 2*(r/a) := by
    rw [mul_div_assoc', div_le_div_iff₀ hl ha]
    nlinarith only [mul_le_mul_of_nonneg_left hal hr.le]
  have hprod : 2*Real.sqrt A*j^2 ≤ C :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi) (by norm_num))
      (pow_le_pow_left₀ hj.le hjG 2) (sq_nonneg _) (by positivity)).trans
        ((le_max_right ..).trans hG')
  have hjlo : r/l/C ≤ j := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr
    calc r/l ≤ 2*(Real.sqrt A*j^3) := hη'.trans (by gcongr)
         _ = (2*Real.sqrt A*j^2)*j := by ring
         _ ≤ _ := by simpa only [mul_comm j C] using mul_le_mul_of_nonneg_right hprod hj.le
  refine ⟨mem_quarticScaleIndices hC hη ((div_le_div_of_nonneg_left hη.le (by norm_num : (0:ℝ)<800)
    (le_max_left 800 _)).trans hlo) (hhi.trans hA'), mem_quarticScaleIndices hC hη hjlo
      (hjG.trans ((le_max_left ..).trans hG')), mem_quarticGridIndices.mpr ?_⟩
  apply (le_div_iff₀ hj).mpr
  rw [abs_mul,abs_of_pos hj] at he
  linarith only [he,hj,mul_comm j |(z:ℝ)|]

/-- The factor j pays for the shear grid at width j. Summing the two
dyadic indices costs at most two logarithms of the shell ratio. -/
theorem quartic_shell_index_sum {C η G X : ℝ} (hC : 1 ≤ C) (hG : 0 ≤ G) (hX : 0 ≤ X)
    (f : ℤ → ℤ → ℤ → ℝ)
    (hf : ∀ m ∈ quarticScaleIndices C η, ∀ n ∈ quarticScaleIndices C η,
      ∀ z ∈ quarticGridIndices (G/(2:ℝ)^n), f m n z ≤ (2:ℝ)^n*X) :
    let T := 1+2*((|Real.log η|+Real.log C)/Real.log 2)
    (∑ m ∈ quarticScaleIndices C η, ∑ n ∈ quarticScaleIndices C η,
      ∑ z ∈ quarticGridIndices (G/(2:ℝ)^n), f m n z) ≤ T^2*((C+2*G)*X) := by
  intro T
  let I := quarticScaleIndices C η
  have hsum (m : ℤ) (hm : m ∈ I) (n : ℤ) (hn : n ∈ I) :
      (∑ z ∈ quarticGridIndices (G/(2:ℝ)^n), f m n z) ≤ (C+2*G)*X := by
    let j := (2:ℝ)^n
    have hj : 0 < j := by dsimp [j]; positivity
    have hjC : j ≤ C := (mem_filter.mp hn).2
    have hc := quarticGridIndices_card (div_nonneg hG hj.le)
    calc
      _ ≤ ∑ _z ∈ quarticGridIndices (G/j), j*X := sum_le_sum (hf m hm n hn)
      _ = ((quarticGridIndices (G/j)).card : ℝ)*(j*X) := by simp
      _ ≤ (1+2*(G/j))*(j*X) := mul_le_mul_of_nonneg_right hc (mul_nonneg hj.le hX)
      _ = (j+2*G)*X := by field_simp <;> ring
      _ ≤ _ := by gcongr
  change (∑ m ∈ I, ∑ n ∈ I, _) ≤ _
  calc
    _ ≤ ∑ _m ∈ I, ∑ _n ∈ I, (C+2*G)*X := sum_le_sum (fun m hm ↦ sum_le_sum (hsum m hm))
    _ = (I.card:ℝ)^2*((C+2*G)*X) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (quarticScaleIndices_card hC) 2) (mul_nonneg (by linarith only [hC,hG]) hX)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
