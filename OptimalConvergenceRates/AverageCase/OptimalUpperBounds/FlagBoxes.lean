import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Exact volumes of the independent derivative slots and point/frame displacement boxes. -/

noncomputable section

open Finset MeasureTheory Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def rectangularBox {I : Type*} (w : I → ℝ) : Set (I → ℝ) := Icc (fun i ↦ -(w i)) w

theorem rectangularBox_volume {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    volume.real (rectangularBox w) = ∏ i, (2*w i) := by
  rw [rectangularBox, measureReal_def, Real.volume_Icc_pi_toReal (fun i ↦ neg_le_self (hw i))]
  apply prod_congr rfl
  intro i _
  simp [two_mul]

/-- Multiplicities in order: gradient E,V,H, Hessian EE,EV,EH,VV,VH,
then cubics EEE and the other soft cubics. -/
def jetMultiplicity (h : ℕ) : Fin 10 → ℕ := ![2,1,h,3,2,2*h,1,h,4,6]

abbrev FlagJetSlots (h : ℕ) := (i : Fin 10) × Fin (jetMultiplicity h i)

def jetWidth (r a : ℝ) : Fin 10 → ℝ := ![r^3,r^2*a,r^2,r^2,r*a,r,a^2,a,r,a]

/-- All other Hessian and cubic entries are unrestricted in this projected box. -/
theorem flag_jet_box_volume (h : ℕ) {r a A : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hA : 0 ≤ A) :
    volume.real (rectangularBox (fun j : FlagJetSlots h ↦ A*jetWidth r a j.1)) =
      (2*A)^Fintype.card (FlagJetSlots h) * r^(20+4*h)*a^(11+h) := by
  have hw (i : Fin 10) : 0 ≤ jetWidth r a i := by fin_cases i <;> simp [jetWidth] <;> positivity
  rw [rectangularBox_volume _ (fun j ↦ mul_nonneg hA (hw _))]
  simp_rw [← mul_assoc]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin]
  simp [Fin.prod_univ_succ,jetWidth,jetMultiplicity,pow_add,pow_mul,mul_pow]
  ring

/-- Two soft translations, one middle translation, hard translations, followed
by EV, EH and VH frame tilts. -/
def thickMultiplicity (h : ℕ) : Fin 6 → ℕ := ![2,1,h,2,2*h,h]

abbrev ThickeningSlots (h : ℕ) := (i : Fin 6) × Fin (thickMultiplicity h i)

def thickWidth (r a : ℝ) : Fin 6 → ℝ := ![r,r^2/a,r^2,r/a,r,a]

theorem flag_thickening_box_volume (h : ℕ) {r a c : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 ≤ c) :
    volume.real (rectangularBox (fun j : ThickeningSlots h ↦ c*thickWidth r a j.1)) =
      (2*c)^Fintype.card (ThickeningSlots h) * (r^(6+4*h)*a^h/a^3) := by
  have hw (i : Fin 6) : 0 ≤ thickWidth r a i := by fin_cases i <;> simp [thickWidth] <;> positivity
  rw [rectangularBox_volume _ (fun j ↦ mul_nonneg hc (hw _))]
  simp_rw [← mul_assoc]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin]
  simp [Fin.prod_univ_succ,thickWidth,thickMultiplicity,pow_add,pow_mul,mul_pow]
  field_simp
  ring_nf
  simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
