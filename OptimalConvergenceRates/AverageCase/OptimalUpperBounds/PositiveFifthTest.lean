import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! A three-pair test for the first, third and fifth longitudinal coefficients.
Nonnegativity at the six real points and the analytic outer bound control the
odd coefficients by the even envelope. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem odd_quintic_samples {a b c M : ℝ} (h : ∀ t : ℝ, t ∈ ({1,1/2,1/4} : Set ℝ) →
    |a*t+b*t^3+c*t^5| ≤ M) : |a| ≤ 512*M ∧ |b| ≤ 512*M ∧ |c| ≤ 512*M := by
  have h₁ := h 1 (by simp)
  have h₂ := h (1/2) (by simp)
  have h₃ := h (1/4) (by simp)
  norm_num at h₁ h₂ h₃
  have hM : 0 ≤ M := (abs_nonneg _).trans h₁
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
      (abs_le.mp h₃).1,(abs_le.mp h₃).2,hM]

theorem stopping_family_quintic_lower {n : ℕ} {f : (Fin n → ℂ) → ℂ} {L : NNReal} {K : ℝ}
    (hR₀ : 0 < L) (hK : 0 ≤ K) (hf : StoppingFamily n f L K) {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {s : ℝ} (hL : s ≤ (L : ℝ)/2)
    (t : ℝ) (ht : |t| ≤ s) :
    let b := directionalCoeff p (realSlice v)
    0 ≤ b 0+b 1*t+b 2*t^2+b 3*t^3+b 4*t^4+b 5*t^5+(2*K/(L : ℝ)^2)*t^6 := by
  intro b
  have hR : 0 < (L : ℝ) := hR₀
  let z := (t : ℂ) • realSlice v
  have hz : ‖z‖ ≤ |t| := by
    change ‖(t : ℂ) • realSlice v‖ ≤ |t|
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ((norm_realSlice_le v).trans hv)
  have hphys : (t : ℂ) • realSlice v=realSlice (t • v) := by ext i; simp [realSlice,smul_eq_mul]
  have hn' : 0 ≤ (f z).re := by
    change 0 ≤ (f ((t : ℂ) • realSlice v)).re
    rw [hphys]
    have hy : ‖t • v‖ ≤ (L : ℝ) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (ht.trans (by linarith))
    exact (Complex.nonneg_iff.mp (hf.nonnegative (t • v) hy)).1
  have H' := directional_taylor_control hp hR₀ (fun u hu ↦ (hf.analytic u hu).differentiableAt.differentiableWithinAt) hf.bound z
  have Herr := geometric_taylor_remainder (H'.2 (by linarith)) (mul_nonneg hK (pow_nonneg hR.le _))
    (by positivity) ((div_le_iff₀ hR).mpr (by linarith)) H'.1 6
  have htail : 2*(K*(L : ℝ)^4)*(‖z‖/(L : ℝ))^6 ≤ (2*K/(L : ℝ)^2)*t^6 := by
    have h₆ := pow_le_pow_left₀ (norm_nonneg _) hz 6
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^6)] at h₆
    calc _ = (2*K/(L : ℝ)^2)*‖z‖^6 := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)
  have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans (Herr.trans htail))).2
  have he (k : ℕ) : (p k (fun _ ↦ z)).re=b k*t^k := directionalCoeff_smul p _ k t
  simp only [Complex.sub_re,Complex.add_re,map_sum,sum_range_succ,sum_range_zero,zero_add,he,pow_zero,pow_one,mul_one] at h'
  linarith only [hn',h']

theorem positive_fifth_family_test {n : ℕ} {f : (Fin n → ℂ) → ℂ} {L : NNReal} {K : ℝ}
    (hR₀ : 0 < L) (hK : 0 ≤ K) (hf : StoppingFamily n f L K) {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) (hL : s ≤ (L : ℝ)/2) :
    let b := directionalCoeff p (realSlice v)
    let M := |b 0| + |b 2| *s^2 + |b 4| *s^4 + (2*K/(L : ℝ)^2)*s^6
    |b 1*s| ≤ 512*M ∧ |b 3*s^3| ≤ 512*M ∧ |b 5*s^5| ≤ 512*M := by
  intro b M
  have hR : 0 < (L : ℝ) := hR₀
  have H (t : ℝ) (ht : |t| ≤ s) : 0 ≤ b 0+b 1*t+b 2*t^2+b 3*t^3+b 4*t^4+b 5*t^5+(2*K/(L : ℝ)^2)*t^6 :=
    stopping_family_quintic_lower hR₀ hK hf hp v hv hL t ht
  apply odd_quintic_samples
  intro t ht
  have ht₀ : 0 ≤ t := by rcases ht with h|h|h <;> rw [h] <;> norm_num
  have ht₁ : t ≤ 1 := by rcases ht with h|h|h <;> rw [h] <;> norm_num
  have hst := mul_le_of_le_one_right hs ht₁
  have hst' := mul_nonneg hs ht₀
  have H₁ := H (s*t) (by rwa [abs_of_nonneg hst'])
  have H₂ := H (-(s*t)) (by rwa [abs_neg,abs_of_nonneg hst'])
  have hpow (k : ℕ) := pow_le_pow_left₀ hst' hst k
  have hval (k : ℕ) : b k*(s*t)^k ≤ |b k| *s^k :=
    mul_le_mul (le_abs_self _) (hpow k) (pow_nonneg hst' _) (abs_nonneg _)
  have h₆ := mul_le_mul_of_nonneg_left (hpow 6) (show 0 ≤ 2*K/(L : ℝ)^2 by positivity)
  have h₀ := le_abs_self (b 0)
  apply abs_le.mpr
  dsimp only [M]
  constructor <;> nlinarith only [H₁,H₂,hval 2,hval 4,h₆,h₀]

theorem positive_fifth_line_test {n : ℕ} (P : StoppingInput n) {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) (hL : s ≤ (P.L : ℝ)/2) :
    let b := directionalCoeff p (realSlice v)
    let M := |b 0| + |b 2| *s^2 + |b 4| *s^4 + (2*P.K/(P.L : ℝ)^2)*s^6
    |b 1*s| ≤ 512*M ∧ |b 3*s^3| ≤ 512*M ∧ |b 5*s^5| ≤ 512*M :=
  positive_fifth_family_test P.radius_pos P.bound_nonneg P.family hp v hv hs hL

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
