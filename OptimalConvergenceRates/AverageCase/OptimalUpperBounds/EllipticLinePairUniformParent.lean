import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMacroLinePair

/-! A working radius proportional to the inverse Taylor error keeps the analytic
radius and the sixth-order error of the subtracted parent uniform in the line weight. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_linepair_uniform_parent {D : ℝ} (hD : 1 ≤ D) :
    ∃ b ε E : ℝ, 1 ≤ b ∧ 0 < ε ∧ 1 ≤ E ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ t : ℝ}, 0 < τ → τ ≤ ε → 0 ≤ t → t ≤ 1/4096 →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      (∀ x : Fin 2 → ℝ, (1/8)*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4) →
      ∀ n m v : ℂ, ‖n‖=1 → ‖m‖=1 → ‖v‖ ≤ 1 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ b →
        let z := (x 0:ℂ)+(x 1:ℂ)*I
        t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ (P.f (realSlice x)).re-ellipticParentValue P v) →
      ∃ T : TaylorParent 2, T.f=(fun z ↦ P.f z-ellipticLinePairSquare t n m v z) ∧ T.K ≤ E ∧
        1/(T.L:ℝ)^2 ≤ E*τ^2 ∧ T.K/(T.L:ℝ)^2 ≤ E*τ^2 := by
  let b := 128*D+1
  let σ := (1000000*D)⁻¹
  let K := 2025*D+257
  let E := K/σ^2
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb₀ := zero_lt_one.trans_le hb
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1000000*D)
  have hsId : D*σ = 1/1000000 := by dsimp only [σ]; field_simp
  have hDs : D*σ^2 ≤ 1/1000000 := by
    calc D*σ^2 = (D*σ)*σ := by ring
         _ ≤ D*σ := mul_le_of_le_one_right (mul_nonneg hD₀.le hσ.le) hσ₁
         _ = _ := hsId
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have hKE : K ≤ E := (le_div_iff₀ (sq_pos_of_pos hσ)).mpr
    (mul_le_of_le_one_right (zero_le_one.trans hK) (pow_le_one₀ hσ.le hσ₁))
  refine ⟨b,σ/b,E,hb,div_pos hσ hb₀,hK.trans hKE,?_⟩
  intro P p hp τ t hτ hτε ht ht₁ hr htail hj h₅ hfloor n m v hn hm hv hpair
  let S : NNReal := ⟨σ/τ,(div_pos hσ hτ).le⟩
  have hS : b ≤ (S:ℝ) := (le_div_iff₀ hτ).mpr (by
    linarith only [(le_div_iff₀ hb₀).mp hτε])
  have hSL : (S:ℝ) ≤ (P.L:ℝ)/2 := by
    have hL : 0 < (P.L:ℝ) := P.radius_pos
    have H := (div_le_iff₀ (sq_pos_of_pos hL)).mp hr
    have H' : (2*σ)^2 ≤ (τ*(P.L:ℝ))^2 := by
      apply le_of_mul_le_mul_left (a := D) _ hD₀
      nlinarith only [H,hDs]
    have hlin := (sq_le_sq₀ (by positivity : 0 ≤ 2*σ) (by positivity : 0 ≤ τ*(P.L:ℝ))).mp H'
    exact (div_le_iff₀ hτ).mpr (by linarith only [hlin])
  have hmacro : 1458*(D*τ)*(S:ℝ)+(2*P.K/(P.L:ℝ)^2)*(S:ℝ)^2 ≤ (1/8)/4 := by
    have H := mul_le_mul_of_nonneg_right htail (sq_nonneg (S:ℝ))
    have h₁ : (D*τ^2)*(S:ℝ)^2=D*σ^2 := by change _*(σ/τ)^2=_; field_simp
    have h₂ : 1458*(D*τ)*(S:ℝ)=1458*(D*σ) := by change _*(σ/τ)=_; field_simp
    linarith only [H,h₁,h₂,hsId,hDs]
  obtain ⟨T,hf,hTL,hTK⟩ := elliptic_linepair_macro_parent P hp S n m v hn hm (hb.trans hS) hSL
    hD₀.le (mul_nonneg hD₀.le hτ.le) (by norm_num : (0:ℝ) ≤ 1/8) ht hb (by linarith only [hS,hSL,P.L.coe_nonneg])
    (hv.trans hb) (hv.trans (hb.trans hS)) (by dsimp only [b]; linarith) (by linarith only [ht₁])
    hmacro hj h₅ hfloor hpair
  have hTK' : T.K ≤ K := by dsimp only [K]; linarith only [hTK,ht₁]
  have hradS : (T.L:ℝ)^2=σ^2/τ^2 := by rw [hTL]; exact div_pow ..
  have H (z : ℝ) (hz : z ≤ K) : z/(T.L:ℝ)^2 ≤ E*τ^2 := by
    rw [hradS,div_div_eq_mul_div]
    change z*τ^2/σ^2 ≤ (K/σ^2)*τ^2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz (sq_nonneg τ)) (sq_nonneg σ)).trans_eq (by ring)
  exact ⟨T,hf,hTK'.trans hKE,H 1 hK,H T.K hTK'⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
