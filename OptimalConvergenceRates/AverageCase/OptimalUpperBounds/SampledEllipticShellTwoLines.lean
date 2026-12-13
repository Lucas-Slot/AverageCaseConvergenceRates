import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellIntervalTwoWells
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChartLines
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordExterior

/-! # The uniform projective two-line lower bound -/

noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A nonnegative projective chord minimum dominates two squared real lines.
The fourth-derivative comparison is needed only in a bounded affine chart.
The two projective lines may coincide. -/
theorem elliptic_projective_two_lines (F : ℂ → ℝ) (a : ℝ) (c k : ℂ)
    (hS : 0 < max ‖c‖ ‖k‖) (hpos : ∀ z, 0 ≤ F z)
    (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (h₀ : ∀ z, |F z-ellipticHomogeneousChordModel a c k z| ≤ max ‖c‖ ‖k‖/4*‖z‖^4)
    (h₄ : ∀ u : ℂ, ‖u‖=1 →
      let f (x : ℝ) := F (u*((x:ℂ)+I))
      ∃ g₁ g₂ g₃ g₄ : ℝ → ℝ, (∀ x ∈ Icc (-24:ℝ) 24, HasDerivAt f (g₁ x) x) ∧
        (∀ x ∈ Icc (-24:ℝ) 24, HasDerivAt g₁ (g₂ x) x) ∧
        (∀ x ∈ Icc (-24:ℝ) 24, HasDerivAt g₂ (g₃ x) x) ∧
        (∀ x ∈ Icc (-24:ℝ) 24, HasDerivAt g₃ (g₄ x) x) ∧
        ∀ x ∈ Icc (-24:ℝ) 24, 24*ellipticChordModel a c k u-max ‖c‖ ‖k‖ ≤ g₄ x) :
    ∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z : ℂ,
      (max ‖c‖ ‖k‖)/48*(conj n*z).re^2*(conj m*z).re^2 ≤ F z := by
  let S := max ‖c‖ ‖k‖
  have Hpole (z : ℂ) (hz : ‖z‖=1) : -S ≤ ellipticChordModel a c k z := by
    have H := (abs_le.mp (h₀ z)).2
    simp only [ellipticHomogeneousChordModel,hz,one_pow,mul_one] at H
    change -S ≤ a+(c*z^2).re+(k*z^4).re
    dsimp only [S]
    linarith only [H,hpos z,hS]
  obtain ⟨u,hu,hgood⟩ := elliptic_chord_positive_direction a c k Hpole
  let P := ellipticChordModel a c k u
  have hP : 0 < P := hS.trans_le hgood
  have H (w : ℂ) : |F (u*w)-P*‖w‖^4| ≤ S/4*‖w‖^4+6*S*|w.im| * ‖w‖^3 := by
    have Hf := h₀ (u*w)
    rw [norm_mul,hu,one_mul] at Hf
    exact (abs_sub_le _ (ellipticHomogeneousChordModel a c k (u*w)) _).trans
      (add_le_add Hf (elliptic_projective_pole_variation a c k u w hu))
  have Hout (w : ℂ) (hw : 24*|w.im| ≤ ‖w‖) : P/2*‖w‖^4 ≤ F (u*w) := by
    have Hq := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ S*‖w‖^3)
    have H₀ := (abs_le.mp (H w)).1
    change S ≤ P at hgood
    nlinarith only [H₀,Hq,mul_le_mul_of_nonneg_right hgood (pow_nonneg (norm_nonneg w) 4)]
  have Hz : F (u*I) ≤ 8*P := by
    have H₀ := (abs_le.mp (H I)).2
    simp only [Complex.norm_I,Complex.I_im,abs_one,one_pow,mul_one] at H₀
    change S ≤ P at hgood
    linarith only [H₀,hgood,hP]
  have He (x : ℝ) (hx : |x|=24) : F (u*I) < F (u*((x:ℂ)+I)) := by
    let w : ℂ := (x:ℂ)+I
    have hw : 24 ≤ ‖w‖ := by simpa [w,hx] using Complex.abs_re_le_norm w
    have hi : |w.im|=1 := by simp [w]
    have Ho := Hout w (by rwa [hi,mul_one])
    have hn : (3:ℝ)^4 ≤ ‖w‖^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hw]) 4
    nlinarith only [Hz,Ho,mul_le_mul_of_nonneg_left hn hP.le,hP]
  obtain ⟨g₁,g₂,g₃,g₄,h₁,h₂,h₃,h₄',hf₄⟩ := h₄ u hu
  obtain ⟨v,hv,b,hb,Hin⟩ := elliptic_interval_two_wells h₁ h₂ h₃ h₄'
    (fun z hz ↦ show S ≤ g₄ z by have H := hf₄ z hz; change 24*P-S ≤ g₄ z at H
                                 change S ≤ P at hgood; linarith only [H,hgood,hP])
    (fun z _ ↦ hpos _) (show (0:ℝ) ∈ Icc (-24) 24 by constructor <;> norm_num)
    (by simpa using He (-24) (by norm_num)) (by simpa using He 24 (by norm_num))
  apply elliptic_chart_two_lines hu (show 0 ≤ S/48 by positivity) hhom Hin
  intro x y he
  let w : ℂ := (x:ℂ)+y*I
  have hw : 24*|w.im| ≤ ‖w‖ := by
    have H := Complex.abs_re_le_norm w
    simpa [w] using he.trans (by simpa [w] using H)
  exact (mul_le_mul_of_nonneg_right (by change S/48 ≤ P/2; change S ≤ P at hgood; linarith only [hgood,hP])
    (pow_nonneg (norm_nonneg w) 4)).trans (Hout w hw)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
