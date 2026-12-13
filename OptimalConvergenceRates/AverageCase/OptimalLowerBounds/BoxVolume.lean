import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.SoftSlots
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue volume of the perturbation box in its retained coordinates. -/

noncomputable section

open MeasureTheory Finset Set
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

abbrev RetainedSlot (h D : ℕ) := {a : MonomialIndex (4+h) D // retained a}

def retainedBox (h D : ℕ) (η r : ℝ) : Set (RetainedSlot h D → ℝ) :=
  Icc (fun a ↦ -(η*r^widthExponent a.val)) (fun a ↦ η*r^widthExponent a.val)

def extendRetained {h D : ℕ} (u : RetainedSlot h D → ℝ) : Form (4+h) D :=
  fun a ↦ if ha : retained a then u ⟨a, ha⟩ else 0

theorem extendRetained_mem_box {h D : ℕ} {η r : ℝ} {u : RetainedSlot h D → ℝ}
    (hu : u ∈ retainedBox h D η r) : extendRetained u ∈ coefficientBox η r := by
  intro a
  by_cases ha : retained a
  · simp only [ha, if_true, extendRetained, dif_pos, abs_le]
    exact ⟨hu.1 ⟨a, ha⟩, hu.2 ⟨a, ha⟩⟩
  · simp [ha, extendRetained]

theorem retainedBox_volume {h D : ℕ} (hD : 4 ≤ D) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    (volume (retainedBox h D η r)).toReal = (2*η)^Fintype.card (RetainedSlot h D) * r^28 := by
  unfold retainedBox
  rw [Real.volume_Icc_pi_toReal (fun a ↦ neg_le_self (by positivity))]
  simp only [sub_neg_eq_add, ← two_mul, ← mul_assoc, prod_mul_distrib, prod_const,
    card_univ, prod_pow_eq_pow_sum, sum_widthExponent hD, mul_pow]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
