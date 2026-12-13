import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRecenteredLowRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentMinimizerLocation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledVertexParent

/-! All inputs for localized elliptic repair at a displaced center of the true
physical parent. The quartic keeps half of its original ellipticity. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_translated_parent (P : TaylorParent 2) {S : ℝ} (hS : 0 < S)
    (hSL : S/(P.L : ℝ) ≤ 1/32) (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ S/2) :
    ∃ V : TaylorParent 2, V.f = (fun z ↦ P.f (realSlice y+z)) ∧ S/(V.L : ℝ) ≤ 1/8 ∧
      V.K*(S/(V.L : ℝ))^2 = 4096*(P.K*(S/(P.L : ℝ))^2) := by
  let L : NNReal := ⟨(P.L : ℝ)/4,by positivity⟩
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hL' : 0 < L := by change 0 < (P.L : ℝ)/4; positivity
  let n : Fin 2 → ℝ := ![1,0]
  let e : Fin 2 → ℝ := ![0,1]
  have hn : ‖n‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; fin_cases i <;> simp [n])
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; fin_cases i <;> simp [e])
  have hs := (div_le_iff₀ hL).mp hSL
  have hspan : ‖y‖+(‖n‖+‖e‖)*(L : ℝ) ≤ P.L := by
    have H := mul_le_mul_of_nonneg_right (add_le_add hn he) hL'.le
    change (‖n‖+‖e‖)*((P.L : ℝ)/4) ≤ (1+1)*((P.L : ℝ)/4) at H
    change ‖y‖+(‖n‖+‖e‖)*((P.L : ℝ)/4) ≤ _
    linarith only [hy,H,hs,hL]
  let V := P.atVertex y n e L hL' hspan
  refine ⟨V,?_,?_,?_⟩
  · funext z
    apply congrArg P.f
    ext1 i
    fin_cases i <;> simp [vertexFrameChart,n,e,realSlice]
  · change S/((P.L : ℝ)/4) ≤ 1/8
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hs]
  · change P.K*(P.L : ℝ)^4/((P.L : ℝ)/4)^4*(S/((P.L : ℝ)/4))^2 = _
    field_simp <;> ring

def ellipticCenteredRepairBound (D A : ℝ) : ℝ := (50000+3080*(A+1)^4)*D

theorem elliptic_recentered_repair_rows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {D A c S τ U : ℝ}
    (hD : 1 ≤ D) (hA : 0 ≤ A) (hS : 0 < S) (hSL : S/(P.L : ℝ) ≤ 1/32)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hU : 0 < U) (hU₁ : U ≤ 1) (hAU : (A+1)*U ≤ 1)
    (hsmall : 46720*D*τ ≤ c) (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ A*(S*U)) (hyS : ‖y‖ ≤ S/2)
    (hrows : ∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) j| ≤ D*(S*U)^(4-j))
    (hpos : ∀ v : Fin 2 → ℝ, c*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S)
    (h₆ : P.K*(S/(P.L : ℝ))^2 ≤ D*τ) :
    let B := ellipticCenteredRepairBound D A
    ∃ (V : TaylorParent 2) (q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
      V.f = (fun z ↦ P.f (realSlice y+z)) ∧ HasFPowerSeriesAt V.f q 0 ∧ S/(V.L : ℝ) ≤ 1/8 ∧
      V.K*(S/(V.L : ℝ))^2 ≤ B*τ ∧
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 2| ≤ B*S^2) ∧
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 3| ≤ B*S*U) ∧
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ B) ∧
      (∀ v : Fin 2 → ℝ, c/2*ellipticRadius v^4 ≤ directionalCoeff q (realSlice v) 4) ∧
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 5| ≤ B*τ/S) := by
  intro B
  let W := 3080*D*(A+1)^4
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWB : W ≤ B := by dsimp [W,B,ellipticCenteredRepairBound]; nlinarith only [hD₀]
  have hB : 50000*D ≤ B := by dsimp [B,ellipticCenteredRepairBound]; nlinarith only [hW]
  obtain ⟨V,hV,hVS,hVK⟩ := elliptic_translated_parent P hS hSL y hyS
  obtain ⟨q,hq⟩ := V.family.analytic 0 (mem_closedBall_self V.L.coe_nonneg)
  have hq' := hq
  rw [hV] at hq'
  have hL : S ≤ (P.L : ℝ)/2 := by
    have H := (div_le_iff₀ (show 0 < (P.L : ℝ) from P.radius_pos)).mp hSL
    linarith only [H,P.radius_pos.le]
  have H (v : Fin 2 → ℝ) := elliptic_recentered_high_rows P hp (realSlice y) hq' hS hL
    ((norm_realSlice_eq y).le.trans hyS) hD₀ hτ h₅ h₆ (realSlice v)
  have HG (v : Fin 2 → ℝ) :
      |directionalCoeff q (realSlice v) 4-directionalCoeff p (realSlice v) 4| ≤ 23360*D*τ*‖v‖^4 := by
    rw [← norm_realSlice_eq v]
    exact (Complex.abs_re_le_norm (_-_)).trans (H v).1
  have HL (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff q (realSlice v) 2| ≤ W*(S*U)^2 ∧ |directionalCoeff q (realSlice v) 3| ≤ W*(S*U) := by
    obtain ⟨H₂,H₃⟩ := elliptic_recentered_low_rows P hp (realSlice y) hq' hD₀ hS hL hτ hτ₁ hA hU hAU
      ((norm_realSlice_eq y).le.trans hy) hrows h₅ h₆ (realSlice v)
    rw [norm_realSlice_eq] at H₂ H₃
    exact ⟨(Complex.abs_re_le_norm _).trans (H₂.trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv))),
      (Complex.abs_re_le_norm _).trans (H₃.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv)))⟩
  refine ⟨V,q,hV,hq,hVS,?_,?_,?_,?_,?_,?_⟩
  · rw [hVK]
    exact (mul_le_mul_of_nonneg_left h₆ (by norm_num)).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hB,hD₀]) hτ)
  · intro v hv
    exact (HL v hv).1.trans (mul_le_mul hWB (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hS.le hU₁) 2)
      (by positivity) (hW.trans hWB))
  · intro v hv
    exact (HL v hv).2.trans ((mul_le_mul_of_nonneg_right hWB (mul_nonneg hS.le hU.le)).trans_eq (mul_assoc B S U).symm)
  · intro v hv
    have hp₄ : |directionalCoeff p (realSlice v) 4| ≤ D := by simpa using hrows 4 (by decide) v hv
    have H₄ := (HG v).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv))
    have hτ' := mul_le_of_le_one_right (show 0 ≤ 23360*D by positivity) hτ₁
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hp₄).1,(abs_le.mp H₄).1,hτ',hB,hD₀],
      by linarith only [(abs_le.mp hp₄).2,(abs_le.mp H₄).2,hτ',hB,hD₀]⟩)
  · intro v
    have herr := (abs_le.mp ((HG v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_ellipticRadius v) 4) (by positivity)))).1
    have hs := mul_le_mul_of_nonneg_right hsmall (pow_nonneg (ellipticRadius_nonneg v) 4)
    nlinarith only [herr,hs,hpos v]
  · intro v hv
    have he := (H v).2
    rw [norm_realSlice_eq] at he
    exact (Complex.abs_re_le_norm _).trans ((he.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hv))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hB,hD₀]) hτ) hS.le))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
