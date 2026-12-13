import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMidpoint

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticMonicQuartic (b c l m x : ℝ) : ℝ := x^4+b*x^3+(2+c)*x^2+l*x+1+m

/-- The conformal shear equation for an actual perturbed quartic has a zero
between the two signed coefficient-error endpoints. -/
theorem elliptic_monic_shear_root {ε b c l m : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hl : |l| ≤ ε) :
    ∃ s : ℝ, |s| ≤ ε ∧
      4*s^3+3*b*s^2+2*(2+c)*s+l+(4*s+b)*Real.sqrt (ellipticMonicQuartic b c l m s) = 0 := by
  let f (s : ℝ) := 4*s^3+3*b*s^2+2*(2+c)*s+l+(4*s+b)*Real.sqrt (ellipticMonicQuartic b c l m s)
  have hf : Continuous f := by unfold f ellipticMonicQuartic; fun_prop
  rw [abs_le] at hb hc hl
  have H := mul_nonneg (show 0 ≤ 2*(2+c)-1 by linarith) hε
  have hp : 0 ≤ f ε := by
    dsimp only [f]
    nlinarith only [H,hl.1,mul_nonneg (show 0 ≤ 4*ε+3*b by linarith) (sq_nonneg ε),
      mul_nonneg (show 0 ≤ 4*ε+b by linarith) (Real.sqrt_nonneg (ellipticMonicQuartic b c l m ε))]
  have hm : f (-ε) ≤ 0 := by
    dsimp only [f]
    nlinarith only [H,hl.2,mul_nonpos_of_nonpos_of_nonneg (show -4*ε+3*b ≤ 0 by linarith) (sq_nonneg ε),
      mul_nonpos_of_nonpos_of_nonneg (show 4*(-ε)+b ≤ 0 by linarith) (Real.sqrt_nonneg (ellipticMonicQuartic b c l m (-ε)))]
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc (neg_le_self hε) hf.continuousOn ⟨hm,hp⟩
  exact ⟨s,abs_le.mpr hs,hz⟩


/-- An actual monic quartic of coefficient error `ε` remains close to unit
height at all shifts `|s|≤ε`. -/
theorem elliptic_monic_shift_height {ε b c l m s : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hl : |l| ≤ ε) (hm : |m| ≤ ε) (hs : |s| ≤ ε) :
    |ellipticMonicQuartic b c l m s-1| ≤ 7*ε := by
  have h₁ := hs.trans hε₁
  have hp (k : ℕ) : |s|^(k+1) ≤ ε := by
    rw [pow_succ]
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) h₁) hs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he : |b*s^3+c*s^2+l*s+m| ≤ 4*ε := by
    calc _ ≤ |b*s^3+c*s^2+l*s|+|m| := abs_add_le .. 
         _ ≤ (|b*s^3+c*s^2|+|l*s|)+|m| := by gcongr; exact abs_add_le ..
         _ ≤ ((|b*s^3|+|c*s^2|)+|l*s|)+|m| := by gcongr; exact abs_add_le ..
         _ ≤ ((ε*1+ε*1)+ε*1)+ε := by
           simp only [abs_mul,abs_pow]
           gcongr <;> first | exact pow_le_one₀ (abs_nonneg _) h₁ | assumption
         _ = _ := by ring
  have hrad : |s^4+2*s^2| ≤ 3*ε := by
    rw [abs_of_nonneg (by positivity)]
    have h₄ : s^4 ≤ ε := by simpa only [show 3+1=4 by decide, ←abs_pow,abs_of_nonneg (show 0 ≤ s^4 by positivity)] using hp 3
    have h₂ : s^2 ≤ ε := by simpa only [show 1+1=2 by decide,sq_abs] using hp 1
    linarith only [h₂,h₄]
  rw [show ellipticMonicQuartic b c l m s-1 = (s^4+2*s^2)+(b*s^3+c*s^2+l*s+m) by
    dsimp [ellipticMonicQuartic]; ring]
  exact (abs_add_le ..).trans (by linarith only [he,hrad])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
