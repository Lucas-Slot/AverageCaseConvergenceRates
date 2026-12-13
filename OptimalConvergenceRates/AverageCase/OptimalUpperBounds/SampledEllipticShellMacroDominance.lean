import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTaylorTail

/-! # Quartic dominance throughout a macro disk for a sampled elliptic parent -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_outer_low_terms (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {B : ℝ} (hB : 0≤B)
    (hlow : ∀ (i : Fin 4) (y : Fin 2 → ℝ), ‖y‖≤1 → |directionalCoeff p (realSlice y) i|≤B)
    (x : Fin 2 → ℝ) (hx : 1≤‖x‖) (i : Fin 4) :
    |directionalCoeff p (realSlice x) i| ≤ B*‖x‖^3 := by
  let r := ‖x‖
  have hr : 0<r := zero_lt_one.trans_le hx
  let y := r⁻¹ • x
  have hy : ‖y‖≤1 := by simp [y,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),r,hr.ne']
  have he : realSlice x=(r:ℂ) • realSlice y := by
    funext j
    simp [realSlice,y,smul_eq_mul,←mul_assoc,hr.ne']
  rw [he,directionalCoeff_smul,abs_mul,abs_of_nonneg (pow_nonneg hr.le _)]
  exact mul_le_mul (hlow i y hy) (pow_le_pow_right₀ hx (by omega)) (pow_nonneg hr.le _) hB

/-- On radii up to a fixed multiple of the reciprocal target scale, the two
Taylor tail powers can be absorbed into the quartic floor. Thus positivity of a
small quartic subtraction extends back to a genuine macroscopic Taylor parent. -/
theorem elliptic_outer_parent_growth (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {B A κ : ℝ} (hB : 0≤B) (hA : 0≤A)
    (hlow : ∀ (i : Fin 4) (y : Fin 2 → ℝ), ‖y‖≤1 → |directionalCoeff p (realSlice y) i|≤B)
    (h₅ : ∀ y : Fin 2 → ℝ, ‖y‖≤1 → |directionalCoeff p (realSlice y) 5| ≤ A)
    (hfloor : ∀ y : Fin 2 → ℝ, κ*‖y‖^4≤directionalCoeff p (realSlice y) 4)
    (x : Fin 2 → ℝ) (hx : 1≤‖x‖) (hL : ‖x‖≤(P.L:ℝ)/2) (hsmall : 16*B≤κ*‖x‖)
    (hmacro : 1458*A*‖x‖+(2*P.K/(P.L:ℝ)^2)*‖x‖^2≤κ/4) :
    κ/2*‖x‖^4 ≤ (P.f (realSlice x)).re := by
  have ht := (elliptic_parent_quartic_error P hp (zero_lt_one.trans_le hx) hL hA h₅
    (norm_realSlice_eq x).le).2
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  change -(1458*A*‖x‖^5+(2*P.K/(P.L:ℝ)^2)*‖x‖^6) ≤ (ellipticQuarticRemainder P p (realSlice x)).re at hh
  simp only [ellipticQuarticRemainder,Complex.sub_re,Complex.re_sum] at hh
  change _ ≤ (P.f (realSlice x)).re - ∑ j ∈ range 5, directionalCoeff p (realSlice x) j at hh
  have H (i : Fin 4) := (abs_le.mp (elliptic_outer_low_terms p hB hlow x hx i)).1
  have hf := hfloor x
  have he := mul_le_mul_of_nonneg_right hmacro (pow_nonneg (norm_nonneg x) 4)
  have hc := mul_le_mul_of_nonneg_right hsmall (pow_nonneg (norm_nonneg x) 3)
  simp only [sum_range_succ,sum_range_zero,zero_add] at hh
  have H₀ : -(B*‖x‖^3)≤directionalCoeff p (realSlice x) 0 := H 0
  have H₁ : -(B*‖x‖^3)≤directionalCoeff p (realSlice x) 1 := H 1
  have H₂ : -(B*‖x‖^3)≤directionalCoeff p (realSlice x) 2 := H 2
  have H₃ : -(B*‖x‖^3)≤directionalCoeff p (realSlice x) 3 := H 3
  nlinarith only [H₀,H₁,H₂,H₃,hf,he,hc,hh]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
