import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaleBudgets

/-! A logarithmic truncation order absorbs the physical tail, including the
inverse volume used when sampling a flag with h hard directions. -/

noncomputable section

open Real

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticShellTruncation (h : ℕ) (r : ℝ) : ℕ :=
  ⌈((34+5*h : ℕ):ℝ)*|log r|/(-log (3/4:ℝ))⌉₊

theorem quarticShellTruncation_size (h : ℕ) :
    ∃ B > (0:ℝ), ∀ r : ℝ, (quarticShellTruncation h r+2 : ℝ) ≤ B*(1+|log r|) := by
  let k := ((34+5*h : ℕ):ℝ)/(-log (3/4:ℝ))
  have hlog : 0 < -log (3/4:ℝ) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have hk : 0 ≤ k := by dsimp [k]; exact div_nonneg (Nat.cast_nonneg _) hlog.le
  refine ⟨3+k,by positivity,?_⟩
  intro r
  have h := Nat.ceil_lt_add_one (a := ((34+5*h : ℕ):ℝ)*|log r|/(-log (3/4:ℝ)))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hlog.le)
  change (⌈_⌉₊:ℝ)+2 ≤ _
  rw [show ((34+5*_:ℕ):ℝ)*|log r|/(-log (3/4:ℝ)) = k*|log r| by dsimp [k]; ring] at h ⊢
  nlinarith only [h,hk,abs_nonneg (log r)]

theorem quarticShellTruncation_tail {r : ℝ} (h : ℕ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    (3/4:ℝ)^(quarticShellTruncation h r+3) ≤ r^(34+5*h) := by
  let p := 34+5*h
  let N := quarticShellTruncation h r
  have hbase : 0 < -log (3/4:ℝ) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  have hN : (p:ℝ)*|log r|/(-log (3/4:ℝ)) ≤ N := Nat.le_ceil _
  have hx := (div_le_iff₀ hbase).mp hN
  rw [abs_of_nonpos (log_nonpos hr.le hr₁)] at hx
  apply (log_le_log_iff (pow_pos (by norm_num : (0:ℝ)<3/4) _) (pow_pos hr _)).mp
  change log ((3/4:ℝ)^(N+3)) ≤ log (r^p)
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hx,hbase]

theorem quarticShellTruncation_physical_tail {r l : ℝ} (h : ℕ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hl : r ≤ l) (hl₁ : l ≤ 1) :
    r^4*(3/4)^(quarticShellTruncation h r+3) ≤ (r^(6+4*h)*l^h/l^3)*r^32 := by
  have hl' := hr.trans_le hl
  calc
    _ ≤ r^4*r^(34+5*h) := mul_le_mul_of_nonneg_left (quarticShellTruncation_tail h hr hr₁) (by positivity)
    _ = (r^(6+4*h)*r^h)*r^32 := by rw [← pow_add,← pow_add,← pow_add]; congr 1 <;> omega
    _ ≤ (r^(6+4*h)*l^h)*r^32 := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_div_self (by positivity) (pow_pos hl' _)
      (pow_le_one₀ hl'.le hl₁)) (by positivity)

theorem real_well_truncation_cost {h : ℕ} {r l j b : ℝ} {a v : ℕ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hl : r ≤ l) (hl₁ : l ≤ 1) (hj : 0 < j) (hb : 0 ≤ b)
    (hjlo : 1/j ≤ (quarticShellTruncation h r+2:ℝ)^a) :
    let N := quarticShellTruncation h r
    let V := (r^(6+4*h)*l^h/l^3)*r^32
    b*(N+2:ℝ)^v*(r^4*(3/4)^(N+3)+V*(1+|log r|)^2*(1/j)^20) ≤
      j*(V*(2*b*(N+2:ℝ)^(v+21*a)*(1+|log r|)^2)) := by
  intro N V
  have hl' := hr.trans_le hl
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have htail : r^4*(3/4)^(N+3) ≤ V := quarticShellTruncation_physical_tail h hr hr₁ hl hl₁
  let p := (N+2:ℝ)^a
  have hp : 1 ≤ p := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hjp : 1 ≤ j*p := by rw [mul_comm j p]; exact (div_le_iff₀ hj).mp hjlo
  have hp₂₀ : 1 ≤ p^20 := one_le_pow₀ hp
  have hL : 1 ≤ (1+|log r|)^2 := one_le_pow₀ (by linarith only [abs_nonneg (log r)])
  let Z := V*(1+|log r|)^2*p^20
  have hf : 0 ≤ V*(1+|log r|)^2 := by positivity
  have h₁ : r^4*(3/4)^(N+3) ≤ Z := htail.trans ((le_mul_of_one_le_right hV hL).trans
    (le_mul_of_one_le_right hf hp₂₀))
  have h₂ : V*(1+|log r|)^2*(1/j)^20 ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjlo 20) hf
  have hsum : r^4*(3/4)^(N+3)+V*(1+|log r|)^2*(1/j)^20 ≤ 2*Z := by linarith only [h₁,h₂]
  calc
    _ ≤ b*(N+2:ℝ)^v*(2*Z) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (b*(N+2:ℝ)^v*(2*Z))*(j*p) := le_mul_of_one_le_right (by dsimp only [Z]; positivity) hjp
    _ = _ := by
      have he : (N+2:ℝ)^(v+21*a) = (N+2:ℝ)^v*(p^20*p) := by
        rw [Nat.mul_comm 21 a,pow_add,pow_mul]
        rfl
      rw [he]
      dsimp only [Z]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
