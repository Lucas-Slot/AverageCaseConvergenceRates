import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.BoxVolume

/-! Full parameter boxes have fixed widths in all rotation and scalar directions. -/

noncomputable section

open Finset MeasureTheory Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

def parameterExponent {h D : ℕ} (a : MonomialIndex (4+h) D) : ℕ :=
  if retained a then widthExponent a else 0

def parameterBox (h D : ℕ) (η r : ℝ) : Set (Form (4+h) D) :=
  Icc (fun a ↦ -(η*r^parameterExponent a)) (fun a ↦ η*r^parameterExponent a)

theorem sum_parameterExponent {h D : ℕ} (hD : 4 ≤ D) :
    ∑ a : MonomialIndex (4+h) D, parameterExponent a = 28 := by
  classical
  have he := Fintype.sum_subtype_add_sum_subtype (retained (h := h) (D := D)) parameterExponent
  rw [← he]
  have h1 (a : RetainedSlot h D) : parameterExponent a.1 = widthExponent a.1 := by simp [parameterExponent, a.2]
  have h0 (a : {a : MonomialIndex (4+h) D // ¬retained a}) : parameterExponent a.1 = 0 := by simp [parameterExponent, a.2]
  simpa only [h1, h0, sum_const_zero, add_zero] using sum_widthExponent (h := h) hD

theorem parameterBox_volume {h D : ℕ} (hD : 4 ≤ D) {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r) :
    volume.real (parameterBox h D η r) = (2*η)^Fintype.card (MonomialIndex (4+h) D) * r^28 := by
  unfold parameterBox Measure.real
  rw [Real.volume_Icc_pi_toReal (fun a ↦ neg_le_self (by positivity))]
  simp only [sub_neg_eq_add, ← two_mul, ← mul_assoc, prod_mul_distrib, prod_const,
    card_univ, prod_pow_eq_pow_sum, sum_parameterExponent hD, mul_pow]

theorem parameterBox_retained {h D : ℕ} {η ε r : ℝ} (hη : η ≤ ε) (hr : 0 ≤ r)
    {z : Form (4+h) D} (hz : z ∈ parameterBox h D η r) :
    (fun a : RetainedSlot h D ↦ z a.1) ∈ retainedBox h D ε r := by
  have hb (a : RetainedSlot h D) : |z a.1| ≤ ε*r^widthExponent a.1 := by
    have hh := abs_le.mpr ⟨hz.1 a.1, hz.2 a.1⟩
    change |z a.1| ≤ η*r^parameterExponent a.1 at hh
    simpa [parameterExponent, a.2] using hh.trans (mul_le_mul_of_nonneg_right hη (pow_nonneg hr _))
  exact ⟨fun a ↦ (abs_le.mp (hb a)).1, fun a ↦ (abs_le.mp (hb a)).2⟩

theorem parameterBox_norm {h D : ℕ} {η r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 1)
    {z : Form (4+h) D} (hz : z ∈ parameterBox h D η r) : ‖z‖ ≤ η := by
  apply (pi_norm_le_iff_of_nonneg hη).mpr
  intro a
  change |z a| ≤ η
  exact (abs_le.mpr ⟨hz.1 a, hz.2 a⟩).trans
    (mul_le_of_le_one_right hη (pow_le_one₀ hr.1 hr.2))

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
