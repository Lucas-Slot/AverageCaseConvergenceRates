import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuartic

/-! A small polynomial correction to an elliptic quartic is globally
nonnegative once its values on the real quarter disk are nonnegative. -/

noncomputable section

open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem deformed_quartic_nonnegative {Q : MvPolynomial (Fin 2) ℝ} {h : ℝ} (D : BidiskWiener)
    (hQ : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ eval x Q) (hD : 256*‖D‖ ≤ h)
    (hlocal : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/4 → 0 ≤ eval x (Q+wienerQuartic D)) :
    ∀ x : Fin 2 → ℝ, 0 ≤ eval x (Q+wienerQuartic D) := by
  intro x
  by_cases hx : ‖x‖ ≤ 1/4
  · exact hlocal x hx
  have hw : max 1 ‖x‖ ≤ 4*‖x‖ := max_le (by linarith) (by linarith [norm_nonneg x])
  have he := (wienerQuartic_growth D x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) hw 4) (norm_nonneg _))
  have hb : |eval x (wienerQuartic D)| ≤ h*‖x‖^4 := by
    calc _ ≤ ‖D‖*(4*‖x‖)^4 := he
         _ = (256*‖D‖)*‖x‖^4 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hD (pow_nonneg (norm_nonneg _) _)
  rw [map_add]
  linarith [(abs_le.mp hb).1,hQ x]

theorem deformed_quartic_factors_of_nonnegative {Q : MvPolynomial (Fin 2) ℝ} (hq : Q.totalDegree ≤ 4)
    {M : ℝ} (hM : 0 ≤ M) (D : BidiskWiener)
    (hQ : ∀ x : Fin 2 → ℝ, eval x Q ≤ M*‖x‖^4)
    (hpos : ∀ x : Fin 2 → ℝ, 0 ≤ eval x (Q+wienerQuartic D)) :
    ∃ m ≤ 6, LocalSquareFactors (complexPolynomialValue (Q+wienerQuartic D)) 1 0
      ((9*Real.sqrt (16*(M+‖D‖)))^2) m := by
  apply quartic_polynomial_factors ((totalDegree_add ..).trans (max_le hq (wienerQuartic_degree D))) hpos zero_le_one (Real.sqrt_nonneg _)
  intro x hx
  rw [Real.sq_sqrt (by positivity),map_add]
  have hx' : ‖x‖ ≤ 2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 4) hM
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..))
    (max_le (by norm_num : (1:ℝ) ≤ 2) hx') 4) (norm_nonneg D)
  nlinarith [hQ x,wienerQuartic_growth D x,le_abs_self (eval x (wienerQuartic D))]

theorem deformed_quartic_factors {Q : MvPolynomial (Fin 2) ℝ} (hq : Q.totalDegree ≤ 4)
    {h M : ℝ} (hM : 0 ≤ M) (D : BidiskWiener)
    (hQ : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ eval x Q ∧ eval x Q ≤ M*‖x‖^4)
    (hD : 256*‖D‖ ≤ h)
    (hlocal : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1/4 → 0 ≤ eval x (Q+wienerQuartic D)) :
    ∃ m ≤ 6, LocalSquareFactors (complexPolynomialValue (Q+wienerQuartic D)) 1 0
      ((9*Real.sqrt (16*(M+‖D‖)))^2) m := by
  exact deformed_quartic_factors_of_nonnegative hq hM D (fun x ↦ (hQ x).2)
    (deformed_quartic_nonnegative D (fun x ↦ (hQ x).1) hD hlocal)

theorem LocalSquareFactors.pullback {n k m : ℕ} {f : (Fin n → ℂ) → ℂ} {g : (Fin k → ℂ) → ℂ}
    {T R h B : ℝ} (H : LocalSquareFactors f R h B m) (φ : (Fin k → ℂ) → (Fin n → ℂ))
    (ha : ∀ z, ‖z‖ ≤ T → AnalyticAt ℂ φ z) (hb : ∀ z, ‖z‖ ≤ T → ‖φ z‖ ≤ R)
    (he : ∀ x : Fin k → ℝ, ‖x‖ ≤ T → ∃ y : Fin n → ℝ,
      φ (realSlice x)=realSlice y ∧ g (realSlice x)=f (realSlice y)) : LocalSquareFactors g T h B m := by
  obtain ⟨u,hu,hu'⟩ := H
  refine ⟨fun i ↦ u i ∘ φ,fun i z hz ↦ ⟨(hu i _ (hb z hz)).1.comp (ha z hz),(hu i _ (hb z hz)).2⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,heval⟩ := he x hx
  have hRy := hb (realSlice x) ((norm_realSlice_le x).trans hx)
  rw [hy,norm_realSlice_eq] at hRy
  simpa only [Function.comp_apply,hy,heval] using hu' y hRy

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
