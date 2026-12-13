import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Choosing the positive pole of the projective chord chart -/

noncomputable section
open Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChordModel (a : ℝ) (c k z : ℂ) : ℝ := a+(c*z^2).re+(k*z^4).re

private theorem elliptic_align_phase (c : ℂ) {n : ℕ} (hn : 0 < n) :
    ∃ z : ℂ, ‖z‖=1 ∧ c*z^n=(‖c‖:ℂ) := by
  by_cases hc : c=0
  · exact ⟨1,by simp,by simp [hc]⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((‖c‖:ℂ)/c) hn
  have H : c*z^n = (‖c‖:ℂ) := by rw [hz]; field_simp
  have h := congrArg norm H
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg c)] at h
  have h' : ‖z‖^n=1 := (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc)) (h.trans (mul_one _).symm)
  exact ⟨z,(pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by simpa using h'),H⟩

private theorem elliptic_quarter_turn (a : ℝ) (c k z : ℂ) :
    ellipticChordModel a c k (I*z) = a-(c*z^2).re+(k*z^4).re := by
  simp [ellipticChordModel,mul_pow,Complex.I_sq,pow_succ]
  <;> ring

/-- Some projective direction has model height at least the largest angular
coefficient. The constant term can be arbitrarily large. -/
theorem elliptic_chord_positive_direction (a : ℝ) (c k : ℂ)
    (h : ∀ z : ℂ, ‖z‖=1 → -max ‖c‖ ‖k‖ ≤ ellipticChordModel a c k z) :
    ∃ z : ℂ, ‖z‖=1 ∧ max ‖c‖ ‖k‖ ≤ ellipticChordModel a c k z := by
  rcases le_total ‖k‖ ‖c‖ with hkc | hck
  · obtain ⟨z,hz,hρ⟩ := elliptic_align_phase c (n:=2) (by decide)
    have H := h (I*z) (by simp [norm_mul,hz])
    rw [elliptic_quarter_turn,hρ,max_eq_left hkc,Complex.ofReal_re] at H
    refine ⟨z,hz,?_⟩
    rw [ellipticChordModel,hρ,max_eq_left hkc,Complex.ofReal_re]
    linarith
  · obtain ⟨z,hz,hρ⟩ := elliptic_align_phase k (n:=4) (by decide)
    obtain ⟨w,hw,hσ⟩ := elliptic_align_phase (-k) (n:=4) (by decide)
    have H₁ := h w hw
    have H₂ := h (I*w) (by simp [norm_mul,hw])
    have Hσ : (k*w^4).re = -‖k‖ := by
      have hh := congrArg Complex.re hσ
      simp only [neg_mul,Complex.neg_re,norm_neg,Complex.ofReal_re] at hh
      linarith
    rw [ellipticChordModel,Hσ,max_eq_right hck] at H₁
    rw [elliptic_quarter_turn,Hσ,max_eq_right hck] at H₂
    have hpos : 0 ≤ a := by linarith
    have Hρ : (k*z^4).re = ‖k‖ := by rw [hρ,Complex.ofReal_re]
    by_cases hp : 0 ≤ (c*z^2).re
    · exact ⟨z,hz,by rw [ellipticChordModel,Hρ,max_eq_right hck]; linarith⟩
    · exact ⟨I*z,by simp [norm_mul,hz],by rw [elliptic_quarter_turn,Hρ,max_eq_right hck]; linarith⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
