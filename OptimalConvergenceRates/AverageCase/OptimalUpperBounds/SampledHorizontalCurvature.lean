import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCurvatureGlobalSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts

/-! Horizontal root radius and vertical curvature for a failed sampled signed chart. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem horizontal_amplitude_ratio {a r j A C Z : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hj : 0 < j) (hA : 0 < A) (hC : 0 < C) (hZ : 0 < Z) (hb : Real.sqrt A*j^2 ≤ Z)
    (hτ : C*(r/a)/(Real.sqrt A*j^3) ≤ C/(1+Z)) : (a^4/(A*r^4))⁻¹ ≤ Z^2 := by
  have H := (div_le_div_iff₀ (by positivity : 0 < Real.sqrt A*j^3) (by positivity : 0 < 1+Z)).mp hτ
  have ha' : (r/a)*(1+Z) ≤ Real.sqrt A*j^3 := by
    apply le_of_mul_le_mul_left (a:=C) _ hC
    nlinarith only [H]
  have hw : r/a ≤ j := by
    apply le_of_mul_le_mul_right (a:=1+Z) _ (by positivity)
    nlinarith only [ha',mul_le_mul_of_nonneg_right hb hj.le,hj.le]
  calc
    _ = A*(r/a)^4 := by rw [inv_div]; field_simp
    _ ≤ A*j^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 4) hA.le
    _ = (Real.sqrt A*j^2)^2 := by rw [mul_pow,Real.sq_sqrt hA.le]; ring
    _ ≤ Z^2 := pow_le_pow_left₀ (by positivity) hb 2

theorem horizontal_fourth_axis_le {q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {W : ℝ}
    (hfour : ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) :
    directionalCoeff q (Pi.single 0 1) 4 ≤ W := by
  let v : Fin 2 → ℝ := Pi.single 0 1
  have he : realSlice v = Pi.single 0 (1:ℂ) := by
    ext i; by_cases h : i=0 <;> simp [realSlice,v,Pi.single_apply,h]
  have hv : ‖v‖ ≤ 1 := by simp [v,Pi.norm_single]
  have hh := hfour v hv
  rw [he] at hh
  exact (le_abs_self _).trans hh

/-- A failed sampled horizontal cap forces both the root-radius estimate and
a uniform bound on the curvature-to-width ratio for this same quartic. -/
theorem signed_horizontal_curvature_controlled_with_span {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ (B₀ C S₀ ε j₀ K L₀ : ℝ) (ρ : DiskCompression), 0 ≤ B₀ ∧ 0 < C ∧ 0 < S₀ ∧
      0 < ε ∧ 0 < j₀ ∧ 0 < K ∧ 0 < L₀ ∧ 0 < (ρ:ℝ) ∧ 4*(G+1)*Q ≤ S₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      a ≤ 1 → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      C*(r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      (∃ P₄ : HorizontalCurvatureQuartic (S.signedProfile hr hj A e) S₀ ρ a₄,
        P₄.rootRadius^2 ≤ K*j*(P₄.verticalCurvature+P₄.rootRadius) ∧ P₄.verticalCurvature ≤ L₀*j) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((δ^2/2)*max B₀ (2*H^2))) (4+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₁,C,S₀,ε,ρ,hB₁,hC,hX,hS,hρ,hε,H⟩ := signed_horizontal_prepared_bidisk
    hM ht hQ hG hZ hW hη (by positivity : 0 ≤ 4*(G+1)*Q)
  obtain ⟨K,L₀,D,hK,hL₀,hD,hsquares⟩ := HorizontalCurvatureQuartic.rectangle_controlled_alternative
  let L := 4*(1+Q)/(S₀*(ρ:ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hK' := zero_lt_one.trans_le hK
  let B₀ := max (M*B₁) (Z^2*((2*W*S₀^4)*D))
  have hB₀ : 0 ≤ B₀ := (mul_nonneg hM hB₁.le).trans (le_max_left ..)
  refine ⟨B₀,C,S₀,min ε (C/(1+Z)),1/(4*L),K*L,L₀*L,ρ,hB₀,hC,hS,lt_min hε (by positivity),
    by positivity,mul_pos hK' hL,mul_pos hL₀ hL,hρ,hX,?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S r j A hr hj hA e hPr ha₁ hj₁ he hZ' hratio q hq hfour a₄ h₄
  have hscale := signed_parent_factor_bound (δ:=δ) ha ha₁
  have cap_bound {b : ℝ} (hb : b ≤ B₀) :
      max (2*B) ((2/(δ^2*a^4))⁻¹*max b (2*H₀^2)) ≤ max (2*B) ((δ^2/2)*max B₀ (2*H₀^2)) := by
    apply max_le_max_left
    exact mul_le_mul hscale (max_le_max_right _ hb) ((by positivity : 0 ≤ 2*H₀^2).trans (le_max_right ..))
      (by positivity)
  rcases H S hr hj hA e hPr he hZ' (hratio.trans (min_le_left ..)) q hq hfour h₄ with hprep | hstop
  · obtain ⟨P₄⟩ := hprep.curvature_quartic
    let T := L*j
    have hT : 0 < T := mul_pos hL hj
    have hT₁ : T ≤ 1/4 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 4*L)).mp hj₁
      dsimp only [T]; nlinarith only [hh]
    have ha₄ := hη.trans_le h₄
    rcases hsquares P₄ ha₄.le hT hT₁ with hroot | hrect
    · exact Or.inl ⟨P₄,by simpa only [T,mul_assoc] using hroot⟩
    · right
      obtain ⟨m,hm,hf⟩ := hrect
      have hY : S₀*(ρ:ℝ)*T = 4*(1+Q)*j := by dsimp [T,L]; field_simp
      have hJ : 4*Q*j ≤ S₀*(ρ:ℝ)*T := by rw [hY]; linarith only [hj]
      have hX' : 4*(1+|e|)*Q ≤ S₀ := by
        apply le_trans _ hX
        apply mul_le_mul_of_nonneg_right _ hQ
        linarith only [he,hj]
      have HC := S.lift_horizontal_certificate hr hj hA hS (mul_pos (mul_pos hS hρ) hT)
        e m hPr hX' hJ hf
      obtain ⟨v,k,hv,hv',hk,hf'⟩ := HC
      have hW₄ : a₄ ≤ W := horizontal_fourth_axis_le hfour
      have hν := horizontal_amplitude_ratio ha hr hj hA hC hZ hZ' (hratio.trans (min_le_right ..))
      have hcost : (a^4/(A*r^4))⁻¹*((2*a₄*S₀^4)*D) ≤ B₀ := by
        apply le_trans _ (le_max_right ..)
        apply mul_le_mul hν _ (by positivity) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by gcongr) hD.le
      rw [hPr] at hf'
      exact ⟨v,k,hv,hv',by omega,hf'.mono le_rfl (cap_bound hcost)⟩
  · obtain ⟨k,hk,hf⟩ := hstop
    exact Or.inr ⟨0,_,le_rfl,le_rfl,by omega,hf.mono le_rfl (cap_bound (le_max_left ..))⟩

theorem signed_horizontal_curvature_controlled {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ (B₀ C S₀ ε j₀ K L₀ : ℝ) (ρ : DiskCompression), 0 ≤ B₀ ∧ 0 < C ∧ 0 < S₀ ∧
      0 < ε ∧ 0 < j₀ ∧ 0 < K ∧ 0 < L₀ ∧ 0 < (ρ:ℝ) ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      a ≤ 1 → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      C*(r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      (∃ P₄ : HorizontalCurvatureQuartic (S.signedProfile hr hj A e) S₀ ρ a₄,
        P₄.rootRadius^2 ≤ K*j*(P₄.verticalCurvature+P₄.rootRadius) ∧ P₄.verticalCurvature ≤ L₀*j) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((δ^2/2)*max B₀ (2*H^2))) (4+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B,C,S,ε,j,K,L,ρ,hB,hC,hS,hε,hj,hK,hL,hρ,_,H⟩ :=
    signed_horizontal_curvature_controlled_with_span hM ht hQ hG hZ hW hη
  exact ⟨B,C,S,ε,j,K,L,ρ,hB,hC,hS,hε,hj,hK,hL,hρ,H⟩

/-- At every sufficiently thin width the actual Kostlan sample either has a
uniform zero-height cap certificate or its four horizontal roots satisfy the
curvature bound at that width. The constants precede the sample and width. -/
theorem signed_horizontal_curvature_alternative {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ (B₀ C S₀ ε j₀ K : ℝ) (ρ : DiskCompression), 0 ≤ B₀ ∧ 0 < C ∧ 0 < S₀ ∧
      0 < ε ∧ 0 < j₀ ∧ 0 < K ∧ 0 < (ρ:ℝ) ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      a ≤ 1 → j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      C*(r/a)/(Real.sqrt A*j^3) ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      (∃ P₄ : HorizontalCurvatureQuartic (S.signedProfile hr hj A e) S₀ ρ a₄,
        P₄.rootRadius^2 ≤ K*j*(P₄.verticalCurvature+P₄.rootRadius)) ∨
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((δ^2/2)*max B₀ (2*H^2))) (4+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,S₀,ε,j₀,K,L,ρ,hB,hC,hS,hε,hj,hK,_,hρ,H⟩ :=
    signed_horizontal_curvature_controlled hM ht hQ hG hZ hW hη
  refine ⟨B₀,C,S₀,ε,j₀,K,ρ,hB,hC,hS,hε,hj,hK,hρ,?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S r j A hr hj' hA e hPr ha₁ hj₁ he hZ' hratio q hq hfour a₄ h₄
  exact (H S hr hj' hA e hPr ha₁ hj₁ he hZ' hratio q hq hfour h₄).imp
    (fun ⟨P₄,hs,_⟩ ↦ ⟨P₄,hs⟩) id

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
