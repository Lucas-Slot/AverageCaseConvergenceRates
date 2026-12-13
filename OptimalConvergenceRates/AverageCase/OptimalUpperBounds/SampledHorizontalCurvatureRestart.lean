import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalCurvature
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellGrid

/-! The fixed horizontal grid restart in the small-curvature branch. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- If the vertical curvature of a failed sampled quartet is at most a fixed
multiple of its width, the jet estimates needed for restarting hold at its
horizontal center. The restarted point belongs to the prescribed finite grid. -/
theorem signed_horizontal_low_curvature_restart {M t Q G Z W N S₀ K L : ℝ} {ρ : DiskCompression}
    (hM : 0 ≤ M) (ht : 0 < t) (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z)
    (hW : 0 ≤ W) (hN : 0 ≤ N) (hS : 0 < S₀) (hρ : 0 < (ρ:ℝ)) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ B₀ C K₀ ε j₀ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < K₀ ∧ 0 < ε ∧ 0 < j₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      j ≤ j₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      0 ≤ a₄ → ∀ P₄ : HorizontalCurvatureQuartic (S.signedProfile hr hj A e) S₀ ρ a₄,
      P₄.rootRadius^2 ≤ K*j*(P₄.verticalCurvature+P₄.rootRadius) → P₄.verticalCurvature ≤ L*j →
      (∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2))) ∨
      let f := realChartValue (S.signedProfile hr hj A e)
      ∀ {ℓ : ℝ}, j ≤ ℓ → ℓ ≤ 1 →
        ∃ g ∈ horizontalShellGrid (S₀/2) j, |g| ≤ S₀/2 ∧ |S₀*P₄.first.re-g| ≤ j ∧
          ∀ y : Fin 2 → ℝ, ‖y‖ ≤ N →
            (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile f (Pi.single 0 g) ℓ) y‖ ≤ K₀) ∧
            ‖iteratedFDeriv ℝ 5 (microProfile f (Pi.single 0 g) ℓ) y‖ ≤ K₀*(ℓ*τ) := by
  obtain ⟨j₀,D,hj₀,_,hjets⟩ :=
    HorizontalCurvatureQuartic.low_curvature_center_jets hK hL hW hS hρ
  obtain ⟨B₀,C,K₀,ε,hB,hC,hK₀,hε,H⟩ := sampled_horizontal_grid_restart
    (D:=D) hM ht hQ hG hZ hW hN (by positivity : 0 ≤ S₀/2)
  refine ⟨B₀,C,K₀,ε,j₀,hB,hC,hK₀,hε,hj₀,?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S r j A hr hj hA e hPr hj' he hZ' τ hτε
    q hq hfour a₄ h₄ P₄ hsize hb
  rcases H S hr hj hA e hPr he hZ' hτε q hq hfour with hstop | hgrid
  · exact Or.inl hstop
  right
  intro f ℓ hℓ hℓ₁
  have hc : |S₀*P₄.first.re| ≤ S₀/2 := by
    rw [abs_mul,abs_of_pos hS]
    nlinarith only [mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans P₄.roots.2.2.1) hS.le]
  exact hgrid hℓ hℓ₁ hc (hjets P₄ h₄ (horizontal_fourth_axis_le hfour) hj hj' hsize hb)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
