import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalCurvatureRestart

/-! Failure of a fixed-rectangle certificate forces a restart at the prescribed
horizontal grid for the same sampled Kostlan form. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- On a sufficiently thin signed chart with a positive horizontal fourth
coefficient, the true sampled objective either has a zero-height certificate
or has uniformly bounded restarted jets at a fixed-grid center. Its fifth
derivative gains the restart length. -/
theorem signed_horizontal_grid_alternative {M t Q G Z W N η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hN : 0 ≤ N) (hη : 0 < η) :
    ∃ B₀ C X K ε j₀ : ℝ, 0 ≤ B₀ ∧ 0 < C ∧ 0 < X ∧ 0 < K ∧ 0 < ε ∧ 0 < j₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r → a ≤ 1 →
      j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      η ≤ directionalCoeff q (Pi.single 0 1) 4 →
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((δ^2/2)*max B₀ (2*H^2))) (4+2*(1+h)^2+((3+h)-2)) ∨
      ∀ {ℓ : ℝ}, j ≤ ℓ → ℓ ≤ 1 →
        ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧ ∀ y : Fin 2 → ℝ, ‖y‖ ≤ N →
          let f := microProfile (realChartValue (S.signedProfile hr hj A e)) (Pi.single 0 g) ℓ
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f y‖ ≤ K) ∧ ‖iteratedFDeriv ℝ 5 f y‖ ≤ K*(ℓ*τ) := by
  obtain ⟨B₁,C₁,S₀,ε₁,j₁,K,L,ρ,hB₁,hC₁,hS,hε₁,hj₁,hK,hL,hρ,H₁⟩ :=
    signed_horizontal_curvature_controlled hM ht hQ hG hZ hW hη
  obtain ⟨B₂,C₂,K₀,ε₂,j₂,hB₂,hC₂,hK₀,hε₂,hj₂,H₂⟩ :=
    signed_horizontal_low_curvature_restart hM ht hQ hG hZ hW hN hS hρ hK.le hL.le
  let B₀ := max B₁ (M*B₂)
  let C := max C₁ C₂
  refine ⟨B₀,C,S₀/2,K₀,min ε₁ ε₂,min j₁ j₂,hB₁.trans (le_max_left ..),
    hC₁.trans_le (le_max_left ..),by positivity,hK₀,lt_min hε₁ hε₂,lt_min hj₁ hj₂,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA e hPr ha₁ hj₀ hb hz τ hτε q hq hfour h₄
  have hc {c' : ℝ} (hc' : c' ≤ C) : c'*(r/a)/(Real.sqrt A*j^3) ≤ τ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) (by positivity)
  have hc₁ := hc (le_max_left C₁ C₂)
  have hc₂ := hc (le_max_right C₁ C₂)
  rcases H₁ S hr hj hA e hPr ha₁ (hj₀.trans (min_le_left ..)) hb hz
    (hc₁.trans (hτε.trans (min_le_left ..))) q hq hfour h₄ with ⟨P₄,hD,hcurv⟩ | hcap
  · rcases H₂ S hr hj hA e hPr (hj₀.trans (min_le_right ..)) hb hz
      (hc₂.trans (hτε.trans (min_le_right ..))) q hq hfour (hη.le.trans h₄) P₄ hD hcurv with
      ⟨k,hk,hf⟩ | hgrid
    · left
      refine ⟨0,_,le_rfl,le_rfl,by omega,hf.mono le_rfl (max_le_max_left _ ?_)⟩
      exact mul_le_mul (signed_parent_factor_bound ha ha₁) (max_le_max_right _ (le_max_right ..))
        ((by positivity : 0 ≤ 2*H^2).trans (le_max_right ..)) (by positivity)
    · right
      intro ℓ hℓ hℓ₁
      obtain ⟨g,hg,hx,_,H⟩ := hgrid hℓ hℓ₁
      refine ⟨g,hg,hx,fun y hy ↦ ⟨(H y hy).1,(H y hy).2.trans ?_⟩⟩
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc₂ (hj.le.trans hℓ)) hK₀.le
  · left
    obtain ⟨v,k,hv,hv',hk,hf⟩ := hcap
    exact ⟨v,k,hv,hv',hk,hf.mono le_rfl (max_le_max_left _
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (le_max_left ..)) (by positivity)))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
