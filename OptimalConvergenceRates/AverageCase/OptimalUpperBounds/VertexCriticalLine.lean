import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltedVertexFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRawLineEstimate

/-! The effective weak-line test at a true critical direction, after a fixed
translation, tilt, and dilation. The certificate covers the prescribed
origin-centered disk of the analytic parent. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_critical_normalization {v q z h s l D κ : ℝ} (hl : 1 ≤ l)
    (hD : 0 ≤ D) (hκ : 0 < κ) (hlarge : 32*D ≤ κ*l^2)
    (hq : |q| ≤ κ/8) (hh : κ ≤ h) (hcurv : 2*v-4*(l^4*q) = l^4*((1+s^2)*h))
    (hz : z ≤ D*(2*l)^2) :
    0 < v ∧ v⁻¹ ≤ 4/κ ∧ v⁻¹*z ≤ 1/2 := by
  have hl' := zero_lt_one.trans_le hl
  have hfour : l^4*(κ/4) ≤ v := by
    have H := mul_le_mul_of_nonneg_left (abs_le.mp hq).1 (pow_nonneg hl'.le 4)
    have H' := mul_le_mul_of_nonneg_left
      (hh.trans (le_mul_of_one_le_left (hκ.le.trans hh) (le_add_of_nonneg_right (sq_nonneg s)))) (pow_nonneg hl'.le 4)
    nlinarith only [H,H',hcurv]
  have hv := (mul_pos (pow_pos hl' 4) (by positivity : 0 < κ/4)).trans_le hfour
  refine ⟨hv,?_,?_⟩
  · rw [inv_eq_one_div,div_le_div_iff₀ hv hκ]
    have H := (le_mul_of_one_le_left (by positivity : 0 ≤ κ/4) (one_le_pow₀ (n := 4) hl)).trans hfour
    linarith only [H]
  · rw [←div_eq_inv_mul,div_le_iff₀ hv]
    nlinarith only [hz,hfour,mul_le_mul_of_nonneg_right hlarge (sq_nonneg l)]

theorem vertex_critical_line {D κ l : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hl : 1 ≤ l)
    (hlarge : 32*D ≤ κ*l^2) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (P : TaylorParent 2) {x e : Fin 2 → ℝ} {s τ R : ℝ},
    2*‖x‖ ≤ (P.L : ℝ) → e 0^2+e 1^2=1 → |s| ≤ 1 → 0 < τ → τ ≤ 1 →
    2*(R+‖x‖) ≤ l/256 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 →
    let f := realChartValue P.f
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ →
    let q := vertexJets f e (vertexNormal e) 4 x
    let b := vertexJets f e (vertexNormal e) 3 x
    mixedCubicAtSlope b s=0 → angularQuarticSlope q s=0 → κ ≤ angularQuarticCurvature q s →
    |binaryQuarticValue q 1 s| ≤ κ/8 →
    ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt P.f p (realSlice x) →
    let v := vertexFrameSeries p (vertexTiltedNormal e s l) (vertexTiltedWeak e s l)
    ∀ N : ℕ, let B := C*(N+2 : ℝ)^d
      chartCertificate P.f R (B*(3/4)^(N+3)) (B*(384*9^(N+4))) (8*(N+5)+1) ∨
      0 < vertexJetCoeff v 2 2 ∧ vertexPhysicalJetSize v (vertexJetCoeff v 2 2)⁻¹ ≤ B*(|binaryQuarticValue q 1 s|+τ^2) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hl₀ := zero_lt_one.trans_le hl
  let F := D*(2*l)^5
  let M := 1+F+4/κ
  let Z := 1+2*(8*l)^6*D+F^2+(8*l)^2*D+l^4
  have hF : 0 < F := by dsimp [F]; positivity
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hF,div_pos (by norm_num : (0:ℝ)<4) hκ]
  have hFM : F ≤ M := by dsimp only [M]; linarith only [div_pos (by norm_num : (0:ℝ)<4) hκ]
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [show 0 ≤ 2*(8*l)^6*D+F^2+(8*l)^2*D+l^4 by positivity]
  obtain ⟨C,d,hC,H⟩ := vertex_raw_line_estimate hM
  refine ⟨C*Z,d,mul_pos hC (zero_lt_one.trans_le hZ),?_⟩
  intro P x e s τ R hcenter he hs hτ hτ₁ hcover htail hrad f hd hd₅ q b hmix hslope hcurv hval p hp v N B
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hx : ‖x‖ < (P.L : ℝ) := by linarith only [hcenter,hL]
  let n := vertexTiltedNormal e s l
  let u := vertexTiltedWeak e s l
  obtain ⟨hu,hn⟩ := vertex_tilted_norm he hs hl₀.le
  let L : NNReal := ⟨(P.L : ℝ)/(8*l),by positivity⟩
  have hL' : 0 < (L : ℝ) := div_pos hL (by positivity)
  have heq : 8*l*(L : ℝ) = (P.L : ℝ) := by change 8*l*((P.L : ℝ)/(8*l)) = _; field_simp
  have hspan : ‖x‖+(‖n‖+‖u‖)*(L : ℝ) ≤ P.L := by
    have H' := mul_le_mul_of_nonneg_right (add_le_add hn hu) hL'.le
    linarith only [H',heq,hcenter]
  let V := P.atVertex x n u L hL' hspan
  have hV : HasFPowerSeriesAt V.f v 0 := vertexFrameSeries_analytic hp n u
  let c := vertexJetCoeff v
  have Hc (i j : ℕ) := vertex_frame_coeff_bound P hx hp hn hu i j
  have htwo : 1 ≤ 2*l := by linarith only [hl]
  have hcoeff (i j : ℕ) (hij : i+j ≤ 5) : |c i j| ≤ F := by
    apply (Hc i j).trans
    apply mul_le_mul _ (pow_le_pow_right₀ htwo hij) (by positivity) hD₀.le
    by_cases h : i+j ≤ 4
    · exact hd _ h
    · rw [show i+j=5 by omega]
      exact hd₅.trans (mul_le_of_le_one_right hD₀.le hτ₁)
  have hfifth (i : ℕ) (hi : i < 5) : |c (i+1) (4-i)| ≤ F*τ := by
    have H' := Hc (i+1) (4-i)
    rw [show i+1+(4-i)=5 by omega] at H'
    exact H'.trans ((mul_le_mul_of_nonneg_right hd₅ (by positivity)).trans_eq (by dsimp only [F]; ring))
  obtain ⟨h₁₂,h₀₄,h₁₃,h₂₂⟩ := vertex_tilted_coefficients P hx hp e s l
  change c 1 2=l^3*mixedCubicAtSlope b s at h₁₂
  change c 0 4=l^4*binaryQuarticValue q 1 s at h₀₄
  change c 1 3=l^4*angularQuarticSlope q s at h₁₃
  change 2*c 2 2-4*c 0 4=l^4*((1+s^2)*angularQuarticCurvature q s-4*s*angularQuarticSlope q s) at h₂₂
  rw [h₀₄,hslope,mul_zero,sub_zero] at h₂₂
  have hz := (le_abs_self _).trans ((Hc 0 2).trans (mul_le_mul_of_nonneg_right (hd 2 (by decide)) (by positivity)))
  obtain ⟨hc,hinv,hδ⟩ := vertex_critical_normalization hl hD₀.le hκ hlarge hval hcurv h₂₂ hz
  let t := l^4*|binaryQuarticValue q 1 s|+(2*(8*l)^6*D+F^2)*τ^2
  have h₄ : |c 0 4| ≤ t := by rw [h₀₄,abs_mul,abs_of_nonneg (pow_nonneg hl₀.le _)]; exact le_add_of_nonneg_right (by positivity)
  have h₆ : 2*V.K/(V.L : ℝ)^2 ≤ t := by
    have he := P.atVertex_tail x n u L hL' hspan
    change V.K/(V.L : ℝ)^2=P.K*(P.L : ℝ)^4/(L : ℝ)^6 at he
    have hh : P.K*(P.L : ℝ)^4/(L : ℝ)^6=(8*l)^6*(P.K/(P.L : ℝ)^2) := by
      change _/((P.L : ℝ)/(8*l))^6 = _; field_simp
    have hb := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (8*l)^6)
    rw [←hh,←he] at hb
    rw [mul_div_assoc]
    dsimp only [t]
    nlinarith only [hb,mul_nonneg (pow_nonneg hl₀.le 4) (abs_nonneg (binaryQuarticValue q 1 s)),
      mul_nonneg (sq_nonneg F) (sq_nonneg τ)]
  have htτ : (F*τ)^2 ≤ t := by
    dsimp only [t]
    nlinarith only [mul_nonneg (pow_nonneg hl₀.le 4) (abs_nonneg (binaryQuarticValue q 1 s)),
      show 0 ≤ 2*(8*l)^6*D*τ^2 by positivity]
  have hCB : C*(N+2 : ℝ)^d ≤ B := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hZ) (by positivity)
  rcases H V v hV (inv_pos.mpr hc) (hinv.trans (by dsimp only [M]; linarith only [hF]))
      (by rw [inv_inv]; exact ((le_abs_self _).trans (hcoeff 2 2 (by decide))).trans hFM)
      (inv_mul_cancel₀ hc.ne') hδ (fun i j h ↦ (hcoeff i j h).trans hFM) h₄ h₆ htτ
      (by change |c 1 2| ≤ _; rw [h₁₂,hmix,mul_zero,abs_zero]; positivity)
      (by change |c 1 3| ≤ _; rw [h₁₃,hslope,mul_zero,abs_zero]; positivity) hfifth N with Hs|Hj
  · left
    exact vertex_tilted_coverage x e he s hl₀ (by norm_num) (by linarith only [hcover])
      (Hs.weaken_bounds (mul_le_mul_of_nonneg_right hCB (by positivity))
        (mul_le_mul_of_nonneg_right hCB (by positivity)) le_rfl)
  · refine Or.inr ⟨hc,?_⟩
    have hrad' : 1/(V.L : ℝ)^2 ≤ (8*l)^2*D*τ^2 := by
      change 1/((P.L : ℝ)/(8*l))^2 ≤ _
      calc _ = (8*l)^2*(1/(P.L : ℝ)^2) := by field_simp
           _ ≤ _ := (mul_le_mul_of_nonneg_left hrad (by positivity)).trans_eq (by ring)
    have htZ : t+1/(V.L : ℝ)^2 ≤ Z*(|binaryQuarticValue q 1 s|+τ^2) := by
      let w := |binaryQuarticValue q 1 s|
      have hw : 0 ≤ w := abs_nonneg _
      have h₁ : l^4 ≤ Z := by dsimp only [Z]; linarith only [show 0 ≤ 1+2*(8*l)^6*D+F^2+(8*l)^2*D by positivity]
      have h₂ : 2*(8*l)^6*D+F^2+(8*l)^2*D ≤ Z := by dsimp only [Z]; linarith only [pow_nonneg hl₀.le 4]
      change l^4*w+(2*(8*l)^6*D+F^2)*τ^2+1/(V.L : ℝ)^2 ≤ Z*(w+τ^2)
      nlinarith only [hrad',mul_le_mul_of_nonneg_right h₁ hw,mul_le_mul_of_nonneg_right h₂ (sq_nonneg τ)]
    exact Hj.trans ((mul_le_mul_of_nonneg_left htZ (by positivity)).trans_eq (by dsimp only [B]; ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
