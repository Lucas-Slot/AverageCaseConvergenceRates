import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetMacroDisk
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartProfile

/-! The target stop applied to a sampled stationary residual. A local
certificate on the enlarged target disk lifts through the actual parent.
Failure leaves bounded low blocks and a fifth block of order τ. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_target_stop :
    ∃ R₀ B₀ A₀ : ℝ, 0 < R₀ ∧ 0 < B₀ ∧ 0 < A₀ ∧
      ∀ {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
        {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      0 ≤ M → ∀ (T : ChartFrame 2) {ν D τ : ℝ} {L : NNReal}, 0 < ν → 0 ≤ D →
        0 < τ → τ ≤ 1 → 2 ≤ (L : ℝ) → 1/τ ≤ (L : ℝ)/2 → 2*(ν*M)/(L : ℝ)^6 ≤ D*τ^2 →
        (∀ z : Fin 2 → ℂ, ‖z‖ ≤ L → ‖complexFrame T z‖ < t) →
        (∀ z : Fin 2 → ℂ, ‖z‖ ≤ Q*(P.r/a) → ‖complexFrame T.symm z‖ ≤ R₀) →
        let g (z : Fin 2 → ℂ) := (ν : ℂ)*S.b (complexFrame T z)
        ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt g q 0 →
          (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ D) →
          ((∀ (i : Fin 5) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) i| ≤ A₀*D) ∧
            ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 5| ≤ A₀*D*τ) ∨
            ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*P.r) 0
              (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨R₀,B₀,A₀,hR₀,hB₀,hA₀,H⟩ := target_macro_disk
  refine ⟨R₀,B₀,A₀,hR₀,hB₀,hA₀,?_⟩
  intro h d a δ c B R t H₀ J M Q V ha hδ p U F P S hM T ν D τ L hν hD hτ hτ₁ hL hτL hsmall hin hout g q hq hfour
  let K := ν*M/(L:ℝ)^4
  have hL₀ : 0 < (L:ℝ) := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN : K*(L:ℝ)^4 = ν*M := div_mul_cancel₀ _ (pow_ne_zero _ hL₀.ne')
  have hf : StoppingFamily 2 g L K := by
    refine ⟨fun z hz ↦ analyticAt_const.mul ((S.analytic_section _ (mem_ball_zero_iff.mpr (hin z
      (mem_closedBall_zero_iff.mp hz)))).comp ((complexFrame T).analyticAt z)),?_,?_⟩
    · intro z hz
      change ‖(ν : ℂ)*S.b (complexFrame T z)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hν.le,hN]
      exact mul_le_mul_of_nonneg_left (S.section_bound _ (mem_ball_zero_iff.mpr
        (hin z (mem_closedBall_zero_iff.mp hz)))) hν.le
    · intro x hx
      change 0 ≤ (ν : ℂ)*S.b (complexFrame T (realSlice x))
      rw [complexFrame_real]
      have h := hin (realSlice x) ((norm_realSlice_le x).trans hx)
      rw [complexFrame_real,norm_realSlice_eq] at h
      exact mul_nonneg (by exact_mod_cast hν.le) (S.nonnegative _ h)
  have he : 2*K/(L : ℝ)^2 = 2*(ν*M)/(L:ℝ)^6 := by dsimp [K]; field_simp
  rcases H hL hK hD hτ hτ₁ hτL (he ▸ hsmall) g q hf hq hfour with hlow | ⟨k,hk,hcert⟩
  · exact Or.inl hlow
  right
  let b₁ (z : Fin 2 → ℂ) := (ν : ℂ)*S.b z
  have hb₁ := hcert.pullback (g := b₁) (complexFrame T.symm) (fun z _ ↦ (complexFrame T.symm).analyticAt z)
    hout (fun x _ ↦ ⟨T.symm x,complexFrame_real _ _,by simp [b₁,g,complexFrame_real]⟩)
  have hres := LocalSquareFactors.rescale_amplitude (a := 1) (b := ν⁻¹) (f := S.b) zero_lt_one
    (inv_nonneg.mpr hν.le) hb₁ (by intro x _; simp [b₁,←mul_assoc,hν.ne'])
  have hm : ν⁻¹*(K*(L:ℝ)^4*B₀) = M*B₀ := by rw [hN]; field_simp
  simp only [one_mul,mul_zero,hm] at hres
  exact ⟨k,hk,by simpa only [mul_zero] using S.lift_factors hres⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
