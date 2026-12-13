import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalPhysicalShiftedRectangle
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares

/-! The grid restart uses an isotropic length in the original signed objective.
Its local factors restrict to the coordinates of the prepared quartic. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem restart_prepared_factors {f : (Fin 2 → ℂ) → ℂ} {S a₄ c σ η B : ℝ} {k : ℕ}
    (d : DiskCompression) (h₄ : 0 < a₄)
    (H : LocalSquareFactors (complexMicroProfile f (Pi.single 0 (S*c)) (S*σ)) 8 η B k) :
    LocalSquareFactors (horizontalPreparedRestart f S d a₄ c σ) 8 (a₄⁻¹*η) (a₄⁻¹*B) k := by
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![z 0, (d : ℂ)*z 1]
  let g (z : Fin 2 → ℂ) := complexMicroProfile f (Pi.single 0 (S*c)) (S*σ) (φ z)
  have hg : LocalSquareFactors g 8 η B k := H.pullback φ (by
    intro z _
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    · exact analyticAt_const.mul ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)) (by
    intro z hz
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i
    · exact (norm_le_pi_norm z 0).trans hz
    · change ‖(d : ℂ)*z 1‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg d.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) d.property.2).trans ((norm_le_pi_norm z 1).trans hz)) (by
    intro x _
    let y : Fin 2 → ℝ := ![x 0,(d : ℝ)*x 1]
    have he : φ (realSlice x) = realSlice y := by ext i; fin_cases i <;> simp [φ,realSlice,y]
    exact ⟨y,he,congrArg (complexMicroProfile f (Pi.single 0 (S*c)) (S*σ)) he⟩)
  have hpoint (z : Fin 2 → ℂ) : realSlice (Pi.single 0 (S*c)) + ((S*σ : ℝ) : ℂ) • φ z =
      (S : ℂ) • ![(c : ℂ)+(σ : ℂ)*z 0,(d : ℂ)*((σ : ℂ)*z 1)] := by
    ext i
    fin_cases i <;> simp [φ,realSlice,Pi.single_apply,smul_eq_mul] <;> ring
  have hh := LocalSquareFactors.rescale_amplitude (f := horizontalPreparedRestart f S d a₄ c σ)
    (a := 1) (b := a₄⁻¹) zero_lt_one (inv_nonneg.mpr h₄.le) hg (by
      intro x _
      simp only [one_smul, g, complexMicroProfile, normalizedResidual, Complex.real_smul, horizontalPreparedRestart]
      rw [hpoint]
      simp only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_mul,mul_inv_rev,mul_pow]
      ring)
  simpa only [one_mul] using hh

/-- A shifted certificate on the restarted isotropic disk gives a certificate
on the entire physical rectangle. A shift in the local objective contributes
four times its value times the fourth power of the physical restart length. -/
theorem HorizontalCurvatureQuartic.restarted_rectangle_controlled (m : ℕ) {B a₀ : ℝ} (hB : 0 ≤ B) (h₀ : 0 < a₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ε=1/(256*horizontalRectangleCost m (a₀⁻¹*B)) ∧
      K=2*max 2 ((3*horizontalRectangleCost m (a₀⁻¹*B))^2) ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic f S d a₄) {c σ η : ℝ} (ρ : DiskCompression),
      0 < S → a₀ ≤ a₄ → |c| ≤ 1/2 → 0 < σ → σ ≤ 1/32 →
      P.rootRadius+|P.first.re-c| ≤ ε*σ → (ρ : ℝ) ≤ ε → 0 ≤ η → η ≤ a₀*ε →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (complexMicroProfile f (Pi.single 0 (S*c)) (S*σ)) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        f ![(S : ℂ)*z 0, ((S*(d : ℝ)*(σ*(ρ : ℝ)) : ℝ) : ℂ)*z 1])
        (1/4) (4*(S*σ)^4*η) ((a₄*S^4)*K) (2+(2*(m+1))^2+1) := by
  obtain ⟨ε,K,hε,hK,hεeq,hKeq,H⟩ := physical_shifted_rectangle_controlled m (mul_nonneg (inv_nonneg.mpr h₀.le) hB)
  refine ⟨ε,K,hε,hK,hεeq,hKeq,?_⟩
  intro f S a₄ d P c σ η ρ hS h₄ hc hσ hσ₀ hroot hρ hη hηε k hk hlocal
  have h₄' := h₀.trans_le h₄
  have hnorm := restart_prepared_factors d h₄' hlocal
  have heta : a₄⁻¹*η ≤ ε := by
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ h₄').mpr (hηε.trans ((mul_le_mul_of_nonneg_right h₄ hε.le).trans_eq (mul_comm ..)))
  have hh := H P ρ hS h₄' hc hσ hσ₀ hroot hρ (by positivity) heta hk
    (hnorm.mono le_rfl (mul_le_mul_of_nonneg_right (inv_anti₀ h₀ h₄) hB))
  rwa [show (a₄*S^4)*(4*σ^4*(a₄⁻¹*η)) = 4*(S*σ)^4*η by field_simp <;> ring] at hh

theorem HorizontalCurvatureQuartic.restarted_rectangle (m : ℕ) {B a₀ : ℝ} (hB : 0 ≤ B) (h₀ : 0 < a₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic f S d a₄) {c σ η : ℝ} (ρ : DiskCompression),
      0 < S → a₀ ≤ a₄ → |c| ≤ 1/2 → 0 < σ → σ ≤ 1/32 →
      P.rootRadius+|P.first.re-c| ≤ ε*σ → (ρ : ℝ) ≤ ε → 0 ≤ η → η ≤ a₀*ε →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (complexMicroProfile f (Pi.single 0 (S*c)) (S*σ)) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        f ![(S : ℂ)*z 0, ((S*(d : ℝ)*(σ*(ρ : ℝ)) : ℝ) : ℂ)*z 1])
        (1/4) (4*(S*σ)^4*η) ((a₄*S^4)*K) (2+(2*(m+1))^2+1) := by
  obtain ⟨ε,K,hε,hK,_,_,H⟩ := restarted_rectangle_controlled m hB h₀
  exact ⟨ε,K,hε,hK,H⟩

/-- Bounded grid jets and the parent Taylor radius give a shifted certificate for
the original objective on the rectangle. The local shift gains one power of the
physical restart length in addition to the fourth-power rescaling. -/
theorem HorizontalCurvatureQuartic.elementary_restarted_rectangle {D a₀ : ℝ} (hD : 1 ≤ D)
    (h₀ : 0 < a₀) :
    ∃ C K ε b : ℝ, 0 < C ∧ 0 < K ∧ 0 < ε ∧ 0 < b ∧
      ∀ (T : TaylorParent 2) {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic T.f S d a₄) {c σ τ : ℝ} (ρ : DiskCompression),
      0 < S → a₀ ≤ a₄ → |c| ≤ 1/2 → 0 < σ → σ ≤ 1/32 →
      P.rootRadius+|P.first.re-c| ≤ ε*σ → (ρ : ℝ) ≤ ε → 0 < τ → (S*σ)*τ ≤ b →
      let x : Fin 2 → ℝ := Pi.single 0 (S*c)
      let ℓ := S*σ
      let g := microProfile (realChartValue T.f) x ℓ
      ‖x‖ ≤ (T.L : ℝ)/2 → 1/(T.L : ℝ)^2 ≤ D*τ^2 → T.K/(T.L : ℝ)^2 ≤ D*τ^2 →
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k g 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 g 0‖ ≤ D*(ℓ*τ) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        T.f ![(S : ℂ)*z 0,((S*(d : ℝ)*(σ*(ρ : ℝ)) : ℝ) : ℂ)*z 1])
        (1/4) (C*ℓ^5*τ) ((a₄*S^4)*K) 259 := by
  obtain ⟨A,V,b,hA,hV,hb,Hlocal⟩ := horizontal_restart_elementary hD
  obtain ⟨ε,K,hε,hK,H⟩ := restarted_rectangle 7 hV.le h₀
  refine ⟨4*A,K,ε,min b (a₀*ε/A),by positivity,hK,hε,lt_min hb (by positivity),?_⟩
  intro T S a₄ d P c σ τ ρ hS h₄ hc hσ hσ₀ hroot hρ hτ hsmall x ℓ g hx hrad htail hj h₅
  have hℓ : 0 < ℓ := mul_pos hS hσ
  obtain ⟨k,hk,hf⟩ := Hlocal T x hℓ hτ (hsmall.trans (min_le_left ..)) hx hrad htail hj h₅
  have hη : A*(ℓ*τ) ≤ a₀*ε := by
    rw [mul_comm A]
    exact (le_div_iff₀ hA).mp (hsmall.trans (min_le_right ..))
  have hs := H P ρ hS h₄ hc hσ hσ₀ hroot hρ (by positivity : 0 ≤ A*(ℓ*τ)) hη hk hf
  convert hs using 1 <;> dsimp only [ℓ] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
