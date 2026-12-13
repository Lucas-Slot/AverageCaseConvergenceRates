import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveTaylorTest

/-! A real bound on a small disk controls all the low directional jets.
The holomorphic fourth-order envelope bounds the truncation error and four
samples on each real line recover the cubic coefficients. -/

noncomputable section
open Set Metric Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem directional_cubic_error {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    {v : E} (hv : ‖v‖ ≤ (R:ℝ)/2) :
    |(f v).re-((f 0).re+directionalCoeff p v 1+directionalCoeff p v 2+directionalCoeff p v 3)| ≤
      2*M*(‖v‖/(R:ℝ))^4 := by
  have hR' : 0 < (R:ℝ) := hR
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  obtain ⟨h,hs⟩ := directional_taylor_control hp hR hd hb v
  have h' := (Complex.abs_re_le_norm _).trans (geometric_taylor_remainder (hs (by linarith)) hM
    (by positivity) ((div_le_iff₀ hR').mpr (by linarith)) h 4)
  have he : p 0 (fun _ ↦ v)=f 0 := by simpa using hp.coeff_zero (fun _ ↦ v)
  simpa only [Complex.sub_re,map_sum,sum_range_succ,sum_range_zero,zero_add,he,directionalCoeff,Complex.add_re] using h'

theorem positive_symmetric_value {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    {v : E} (hv : ‖v‖ ≤ (R:ℝ)/2) (hn : 0 ≤ (f (-v)).re) :
    (f v).re ≤ 2*(f 0).re+2*directionalCoeff p v 2+4*M*(‖v‖/(R:ℝ))^4 := by
  have H := (abs_le.mp (directional_cubic_error hp hR hd hb hv)).2
  have H' := (abs_le.mp (directional_cubic_error hp hR hd hb (v := -v) (by rwa [norm_neg]))).2
  have he (k : ℕ) : directionalCoeff p (-v) k=directionalCoeff p v k*(-1:ℝ)^k := by
    simpa using directionalCoeff_smul p v k (-1)
  simp only [he,norm_neg] at H'
  linarith only [hn,H,H']

theorem real_disk_taylor_jets {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) {R : NNReal} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ} (hb : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ M)
    {σ A : ℝ} (hσ : 0 < σ) (hσR : σ ≤ (R:ℝ)/2) {v : E} (hv : ‖v‖ ≤ 1)
    (hs : ∀ u : ℝ, |u| ≤ 1 → |(f (((u*σ:ℝ):ℂ) • v)).re| ≤ A*σ^4) (i : Fin 4) :
    |directionalCoeff p v i| ≤ 8*(A+2*M/(R:ℝ)^4)*σ^(4-i.val) := by
  let b (k : ℕ) := directionalCoeff p v k*σ^k
  let J := (A+2*M/(R:ℝ)^4)*σ^4
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_closedBall_self R.coe_nonneg))
  have hR' : 0 < (R:ℝ) := hR
  have H (u : ℝ) (hu : |u| ≤ 1) :
      |(f 0).re+b 1*u+b 2*u^2+b 3*u^3| ≤ J := by
    let z := ((u*σ:ℝ):ℂ) • v
    have hz : ‖z‖ ≤ σ := by
      rw [show ‖z‖=|u| *σ*‖v‖ by simp [z,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hσ]]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hσ.le) hv).trans (mul_le_of_le_one_left hσ.le hu)
    have he := directional_cubic_error hp hR hd hb (hz.trans hσR)
    have he' : 2*M*(‖z‖/(R:ℝ))^4 ≤ (2*M/(R:ℝ)^4)*σ^4 := by
      rw [div_pow]; apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hz 4) (pow_nonneg hR'.le _)) (by positivity : 0 ≤ 2*M)).trans_eq; ring
    have hpoly (k : ℕ) : directionalCoeff p z k=b k*u^k := by
      rw [show directionalCoeff p z k=_ from directionalCoeff_smul p v k (u*σ),mul_pow]; dsimp [b]; ring
    have e := he.trans he'
    rw [hpoly,hpoly,hpoly,pow_one] at e
    have hu' := hs u hu
    change |(f z).re| ≤ _ at hu'
    apply abs_le.mpr
    dsimp only [J]
    constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp hu').1,(abs_le.mp hu').2]
  have h₀ := H 0 (by norm_num)
  have h₁ := H 1 (by norm_num)
  have h₂ := H (-1) (by norm_num)
  have h₃ := H (1/2) (by norm_num)
  have h₄ := H (-1/2) (by norm_num)
  norm_num at h₀ h₁ h₂ h₃ h₄
  have hJ : 0 ≤ J := (abs_nonneg _).trans h₀
  have he : directionalCoeff p v 0=(f 0).re := congrArg Complex.re (hp.coeff_zero _)
  have hh : |b i| ≤ 8*J := by
    fin_cases i
    · change |directionalCoeff p v 0*σ^0| ≤ _
      simp only [he,pow_zero,mul_one]; linarith
    all_goals first | change |b 1| ≤ 8*J | change |b 2| ≤ 8*J | change |b 3| ≤ 8*J
    all_goals
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
        (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp h₄).2,(abs_le.mp h₀).1,(abs_le.mp h₀).2,hJ]
  apply le_of_mul_le_mul_right (a := σ^i.val) _ (pow_pos hσ _)
  have hs₄ : σ^(4-i.val)*σ^i.val=σ^4 := by rw [← pow_add]; congr 1; omega
  rw [mul_assoc,hs₄]
  simpa only [b,abs_mul,abs_pow,abs_of_pos hσ,J,mul_assoc] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
