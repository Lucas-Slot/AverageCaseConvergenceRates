import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds

/-! The improved horizontal height with the actual dyadic variables used in the shell mean. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem narrow_horizontal_restarted_height {M t Q G A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ C V₀ j₀ L₀ : ℝ, 0 < C ∧ 0 < j₀ ∧ 1 ≤ L₀ ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r L : ℝ} (hr : 0 < r) (m n z : ℤ),
      let A := (2 : ℝ)^m
      let j := (2 : ℝ)^n
      let e := j*z
      let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
        ((2 : ℝ)^(m-2)) e)) 0).2.2
      P.r = r → r ≤ a → a ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → L₀ ≤ L →
      r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → j ≤ j₀ → 1 ≤ q 0 → ‖q‖ ≤ 24 →
      ∀ {R' V' : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
      259+2*(1+h)^2+((3+h)-2) ≤ N →
      chartCertificate P.f R' (C*r^4*(r/a)*(Real.sqrt A*j^2)) V' N := by
  obtain ⟨C,V₀,j₁,ε,hC,hj₁,hε,Hcap⟩ :=
    sampled_horizontal_restart_height (B := B) (H := H) hM ht hQ hG (Real.sqrt_pos.mpr hA₀)
      (by norm_num : (0 : ℝ) < 120) zero_lt_one hA₀ hδ
  let L₀ := max 1 (2/ε)
  refine ⟨C,V₀,min j₁ 1,L₀,hC,lt_min hj₁ zero_lt_one,le_max_left ..,?_⟩
  intro h d a c R J V ha x U F P S r L hr m n z A j e q hPr hra ha₁ hA₁ he hL hcut hj' hlead hq R' V' N hR' hV' hN
  let A' := (2 : ℝ)^(m-2)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hpow : A' = A/4 := by rw [show A' = (2 : ℝ)^m/(2 : ℝ)^2 from zpow_sub₀ (by norm_num) _ _]; norm_num [A]
  have hAA : A' ≤ A := by rw [hpow]; linarith
  have hsqrt : Real.sqrt A' = Real.sqrt A/2 := by rw [hpow,Real.sqrt_div hA.le]; norm_num
  have hs : Real.sqrt A'*j^2 ≤ Real.sqrt A₀ := (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (pow_le_one₀ hj.le (hj'.trans (min_le_right ..)))).trans (Real.sqrt_le_sqrt (hAA.trans hA₁))
  have hLp := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ L₀).trans hL)
  have hLε := (div_le_iff₀ hε).mp ((le_max_right .. : 2/ε ≤ L₀).trans hL)
  have hsmall : (r/a)/(Real.sqrt A'*j^3) ≤ ε := by
    rw [hsqrt,show (r/a)/(Real.sqrt A/2*j^3) = 2*(r/(a*j)/(Real.sqrt A*j^2)) by ring]
    apply (mul_le_mul_of_nonneg_left hcut (by norm_num : (0 : ℝ) ≤ 2)).trans
    rw [one_div,← div_eq_mul_inv]
    exact (div_le_iff₀ hLp).mpr (by linarith)
  obtain ⟨p,hp,hfirst,hfour⟩ := S.signed_bin_fourth_bounds hr hj hA' e hM ht hlead hq
  obtain ⟨y,k,hy,hheight,hk,hf⟩ := Hcap S hr hj hA' e hPr hra ha₁ (hAA.trans hA₁)
    (hj'.trans (min_le_left ..)) he hs hsmall p hp hfour (hfirst.symm ▸ hlead)
  refine ⟨y,k,hy,hheight.trans ?_,hk.trans hN,hf.mono hR' hV'⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAA) (sq_nonneg _))
    (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
