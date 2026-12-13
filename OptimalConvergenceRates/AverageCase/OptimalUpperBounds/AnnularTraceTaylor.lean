import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularFactorBound

/-! Obtain the inner-circle amplitude estimate directly from nonnegativity on
the two real intervals and a quadratic Taylor bound on the positive disk part. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem real_annular_taylor {m L γ η s : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hs : 0 < s) (hs₁ : s ≤ 1/2) (hL : |L| ≤ γ^2)
    (hp : ∀ t : ℝ, s ≤ |t| → |t| ≤ 1/2 → 0 ≤ m+L*t+(γ*t)^2+η^2) :
    let b := Real.sqrt (max m 0)
    |m-b^2| ≤ (γ*s)^2+η^2 ∧ |L| ≤ 2*γ^2*s+2*γ*(b+η) := by
  intro b
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb₂ : b^2 = max m 0 := Real.sq_sqrt (le_max_right ..)
  have hmb : m ≤ b^2 := hb₂ ▸ le_max_left .. 
  have h₁ := hp s (by simp [abs_of_pos hs]) (by simpa [abs_of_pos hs] using hs₁)
  have h₂ := hp (-s) (by simp [abs_of_pos hs]) (by simpa [abs_of_pos hs] using hs₁)
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr hmb),hb₂]
    rcases le_total m 0 with h|h
    · rw [max_eq_right h]; nlinarith only [h₁,h₂]
    · rw [max_eq_left h]; nlinarith only [sq_nonneg (γ*s),sq_nonneg η]
  · have hpos : 0 < 2*γ^2 := by positivity
    by_cases h : |L| ≤ 2*γ^2*s
    · linarith only [h, mul_nonneg hγ.le (add_nonneg hb hη)]
    let t := -L/(2*γ^2)
    have ht : |t| = |L|/(2*γ^2) := by simp [t,abs_div,abs_of_pos hpos]
    have hts : s ≤ |t| := by
      rw [ht,le_div_iff₀ hpos]
      exact (mul_comm s _).le.trans (le_of_not_ge h)
    have ht₁ : |t| ≤ 1/2 := by rw [ht,div_le_iff₀ hpos]; linarith only [hL]
    have H := hp t hts ht₁
    have Ht : (m+L*t+(γ*t)^2+η^2)*(4*γ^2) = 4*γ^2*(m+η^2)-L^2 := by
      dsimp [t]; field_simp; ring
    have hq : L^2 ≤ 4*γ^2*(m+η^2) :=
      sub_nonneg.mp (Ht ▸ mul_nonneg H (by positivity))
    have hq' : |L|^2 ≤ (2*γ*(b+η))^2 := by
      rw [sq_abs]
      calc _ ≤ 4*γ^2*(m+η^2) := hq
           _ ≤ 4*γ^2*(b^2+η^2) := by gcongr
           _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg γ) (mul_nonneg hb hη)]
    have hL' := (sq_le_sq₀ (abs_nonneg L) (show 0 ≤ 2*γ*(b+η) by positivity)).mp hq'
    linarith only [hL',mul_nonneg (sq_nonneg γ) hs.le]

/-- A nonnegative real trace within a quadratic Taylor error of `m+L*z`
has the required square-root-scale estimate on the inner circle. -/
theorem annular_inner_taylor {f : ℂ → ℂ} {m L γ η s : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hs : 0 < s) (hs₁ : s ≤ 1/2) (hL : |L| ≤ γ^2)
    (hn : ∀ t : ℝ, s ≤ |t| → |t| ≤ 1/2 → 0 ≤ (f t).re)
    (ht : ∀ z : ℂ, s ≤ ‖z‖ → ‖z‖ ≤ 1/2 →
      ‖f z - ((m : ℂ)+(L : ℂ)*z)‖ ≤ (γ*‖z‖)^2+η^2) :
    let b := Real.sqrt (max m 0)
    let e := 4*(γ*s+η)
    ∀ z : ℂ, ‖z‖ = s → ‖f z-(b : ℂ)^2‖ ≤ b*e+e^2 := by
  intro b e
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hp (t : ℝ) (h₁ : s ≤ |t|) (h₂ : |t| ≤ 1/2) :
      0 ≤ m+L*t+(γ*t)^2+η^2 := by
    have H := ht (t : ℂ) (by simpa using h₁) (by simpa using h₂)
    have hr := re_le_norm (f t - ((m : ℂ)+(L : ℂ)*(t : ℂ)))
    have hh := hr.trans H
    simp only [sub_re,add_re, ← ofReal_mul,ofReal_re, Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
    nlinarith only [hh, hn t h₁ h₂]
  obtain ⟨hm,hLv⟩ := real_annular_taylor hγ hη hs hs₁ hL hp
  change |m-b^2| ≤ _ at hm
  change |L| ≤ 2*γ^2*s+2*γ*(b+η) at hLv
  intro z hz
  have H := ht z hz.ge (hz.trans_le hs₁)
  rw [hz] at H
  have heq : f z-(b : ℂ)^2 =
      (f z-((m : ℂ)+(L : ℂ)*z))+(L : ℂ)*z+((m-b^2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply add_le_add (norm_add_le ..) le_rfl |>.trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,hz]
  dsimp only [e]
  nlinarith only [H, hm, mul_le_mul_of_nonneg_right hLv hs.le,
    sq_nonneg (γ*s), sq_nonneg η, mul_nonneg (mul_nonneg hγ.le hs.le) hη,
    mul_nonneg hb (mul_nonneg hγ.le hs.le),mul_nonneg hb hη]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
