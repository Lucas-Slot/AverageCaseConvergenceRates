import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagDerivativeSlots

/-! Conversion from tensor weights to the ten rectangular widths in the Gaussian count. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def chartAxisWeight {h : ℕ} (r a : ℝ) : Fin (3+h) → ℝ :=
  Fin.addCases (fun i : Fin 3 ↦ if i = 2 then a else r) (fun _ ↦ 1)

def tensorWidth {ι : Type*} (w : ι → ℝ) (r : ℝ) : List ι → ℝ
  | [i] => r^2*w i
  | [i,j] => w i*w j
  | [i,j,k] => w i+w j+w k
  | _ => 0

set_option maxHeartbeats 1200000 in
theorem slot_weight_width {h : ℕ} {r a : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (j : DerivativeSlot h) :
    tensorWidth (chartAxisWeight r a) r (slotDirections j) ≤ 3*jetWidth r a (slotKind j) := by
  have ha := hr.trans hra
  rcases j with p | ⟨j,o⟩
  · have H := p.property
    generalize h₀ : p.val 0 = i₀
    generalize h₁ : p.val 1 = i₁
    generalize h₂ : p.val 2 = i₂
    have H' : softOrder p.val = i₀.val+i₁.val+i₂.val := by
      simp [softOrder,Fin.sum_univ_succ,h₀,h₁,h₂,add_assoc]
    rw [H'] at H
    have hr₂a := mul_nonneg (sq_nonneg r) ha
    have hr₃ := mul_nonneg (sq_nonneg r) hr
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂
    all_goals try (norm_num at H; done)
    all_goals norm_num [slotDirections,slotKind,softKind,H',h₀,h₁,h₂,tensorWidth,chartAxisWeight,jetWidth,List.replicate_succ]
    all_goals nlinarith [mul_nonneg hr ha,sq_nonneg r,sq_nonneg a]
  · cases o with
    | none => simp [slotDirections,slotKind,hardKind,tensorWidth,chartAxisWeight,jetWidth] <;> nlinarith [sq_nonneg r]
    | some i =>
      fin_cases i <;> simp [slotDirections,slotKind,hardKind,tensorWidth,chartAxisWeight,jetWidth] <;> linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
