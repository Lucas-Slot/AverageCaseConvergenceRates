import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives

/-! A parent chart normalized to hard curvature one has a fixed complex
working radius. Real positivity controls both odd Taylor coefficients
uniformly from its value, Hessian, and outer fourth-order envelope. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_parent_amplitude {n : ℕ} {R : NNReal} {K J : ℝ} (hR : 2 ≤ (R:ℝ))
    (hK : 0 ≤ K) (hJ : 0 < J) (f : (Fin n → ℂ) → ℂ)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*(R:ℝ)^4)
    (hn : ∀ y : Fin n → ℝ, ‖y‖ ≤ R → 0 ≤ f (realSlice y))
    (hval : (f 0).re ≤ J) (hess : ∀ y : Fin n → ℝ, ‖y‖ ≤ 1 → directionalCoeff p (realSlice y) 2 ≤ J) :
    let A := 1+8*(K+J)
    ∀ z : Fin n → ℂ, ‖z‖ ≤ 1/4 → ‖f z‖ ≤ 81*(4*A^4+2*K)+164*K := by
  intro A
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hR' : 0 < R := by change 0 < (R:ℝ); linarith
  have hzero : (0:Fin n → ℂ) = realSlice 0 := by ext i; simp [realSlice]
  have hzero' := (Complex.nonneg_iff.mp (hn 0 (by simp))).1
  rw [← hzero] at hzero'
  have hj (i : Fin 4) (v : Fin n → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff p (realSlice v) i.val| ≤ A^(4-i.val) := by
    let b (k : ℕ) := directionalCoeff p (realSlice v) k
    have H (u : ℝ) (hu : |u| ≤ 1) :
        0 ≤ (f 0).re/J + (b 1/J)*u + (b 2/J)*u^2 + (b 3/J)*u^3 + (2*K/J)*u^4 := by
      have hy : ‖u • v‖ ≤ (R:ℝ) := by
        rw [norm_smul,Real.norm_eq_abs]
        exact ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hu).trans (by linarith)
      have he : (u:ℂ) • realSlice v = realSlice (u • v) := by ext j; simp [realSlice,smul_eq_mul]
      have h := directional_cubic_nonnegative hp hR' (fun y hy ↦ (hf y hy).differentiableAt.differentiableWithinAt)
        hb ((norm_realSlice_le v).trans hv) (hu.trans (by linarith)) (he ▸ (Complex.nonneg_iff.mp (hn _ hy)).1)
      have hRpos : (R:ℝ) ≠ 0 := (show 0 < (R:ℝ) from hR').ne'
      rw [show 2*(K*(R:ℝ)^4)/(R:ℝ)^4=2*K by field_simp] at h
      convert div_nonneg h hJ.le using 1 <;> dsimp [b] <;> ring
    obtain ⟨hb₁,hb₂,hb₃⟩ := positive_cubic_coefficients (by norm_num : (0:ℝ)<1) (div_nonneg (by positivity) hJ.le)
      H (by simpa using (div_le_one hJ).mpr hval) (by simpa using (div_le_one hJ).mpr (hess v hv))
    simp only [one_pow,mul_one,abs_div,abs_of_pos hJ] at hb₁ hb₂ hb₃
    have bound (k : ℕ) (D : ℝ) (h : |b k|/J ≤ D*(2*K/J+2)) : |b k| ≤ D*(2*K+2*J) :=
      ((div_le_iff₀ hJ).mp h).trans_eq (by field_simp <;> ring)
    have h₁ := bound 1 3 hb₁
    have h₂ := bound 2 1 (by simpa using hb₂)
    have h₃ := bound 3 4 hb₃
    have ha {m : ℕ} (hm : 1 ≤ m) : A ≤ A^m := by simpa using pow_le_pow_right₀ hA hm
    fin_cases i
    · have h₀ : directionalCoeff p (realSlice v) 0=(f 0).re := congrArg Complex.re (hp.coeff_zero _)
      change |directionalCoeff p (realSlice v) 0| ≤ A^4
      rw [h₀,abs_of_nonneg hzero']
      exact hval.trans ((show J ≤ A by dsimp [A]; linarith).trans (ha (by decide)))
    · change |b 1| ≤ A^3
      exact h₁.trans ((show 3*(2*K+2*J) ≤ A by dsimp [A]; linarith).trans (ha (by decide)))
    · change |b 2| ≤ A^2
      exact h₂.trans ((show 1*(2*K+2*J) ≤ A by dsimp [A]; linarith).trans (ha (by decide)))
    · change |b 3| ≤ A^1
      rw [pow_one]
      exact h₃.trans (by dsimp [A]; linarith)
  intro z hz
  simpa only [mul_one,one_pow] using complex_stopping_amplitude hR' hK hA (by norm_num : (0:ℝ)<1)
    (by linarith) hp hf hb (fun y hy ↦ (Complex.nonneg_iff.mp (hn y hy)).2.symm)
    (fun i v hv ↦ by
      change |directionalCoeff p (realSlice v) i.val| ≤ (A*1)^(4-i.val)
      rw [mul_one]
      exact hj i v hv) z hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
