import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! A real-on-real holomorphic square factorization of a binary quadratic
form whose normalized matrix is close to the identity. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem analytic_binary_matrix_squares {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {curv T : ℝ} (hcurv : 0 < curv) (hT : 0 ≤ T) (a b c x y : E → ℂ)
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U) (hc : AnalyticOnNhd ℂ c U)
    (hx : AnalyticOnNhd ℂ x U) (hy : AnalyticOnNhd ℂ y U)
    (hnear : ∀ z ∈ U, ‖a z-(curv:ℂ)‖ ≤ curv/8 ∧ ‖b z‖ ≤ curv/8 ∧ ‖c z-(curv:ℂ)‖ ≤ curv/8)
    (hxy : ∀ z ∈ U, ‖x z‖ ≤ T ∧ ‖y z‖ ≤ T) :
    ∃ p q : E → ℂ, AnalyticOnNhd ℂ p U ∧ AnalyticOnNhd ℂ q U ∧ ∀ z ∈ U,
      p z^2+q z^2 = a z*x z^2+2*b z*x z*y z+c z*y z^2 ∧
      ‖p z‖^2 ≤ 5*curv*T^2 ∧ ‖q z‖^2 ≤ 5*curv*T^2 ∧
      ((a z).im = 0 → (b z).im = 0 → (c z).im = 0 → (x z).im = 0 → (y z).im = 0 →
        (p z).im = 0 ∧ (q z).im = 0) := by
  let d (z : E) := c z - (b z/a z)*b z
  have hre (w : ℂ) (hw : ‖w-(curv:ℂ)‖ ≤ curv/4) : 0 < w.re := by
    have H := (abs_le.mp ((abs_re_le_norm _).trans hw)).1
    rw [sub_re,ofReal_re] at H
    linarith
  have hnorm (w : ℂ) (t : ℝ) (hw : ‖w-(curv:ℂ)‖ ≤ t) : ‖w‖ ≤ curv+t := by
    have H := norm_add_le (w-(curv:ℂ)) (curv:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hcurv.le] at H
    linarith
  have haR (z) (hz : z ∈ U) : 0 < (a z).re := hre _ ((hnear z hz).1.trans (by linarith))
  have ha₀ (z) (hz : z ∈ U) : a z ≠ 0 := by intro h; simpa [h] using haR z hz
  have hratio (z) (hz : z ∈ U) : ‖b z/a z‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr (ha₀ z hz))]
    have G := norm_add_le ((curv:ℂ)-a z) (a z)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hcurv.le,norm_sub_rev] at G
    linarith [(hnear z hz).1,(hnear z hz).2.1]
  have hd (z) (hz : z ∈ U) : ‖d z-(curv:ℂ)‖ ≤ curv/4 := by
    rw [show d z-(curv:ℂ)=(c z-(curv:ℂ))-(b z/a z)*b z by dsimp [d]; ring]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    linarith [mul_le_of_le_one_left (norm_nonneg (b z)) (hratio z hz),(hnear z hz).2.1,(hnear z hz).2.2]
  obtain ⟨u,hu,huv,hub,hur⟩ := analytic_sqrt_unit ha haR
  obtain ⟨v,hv,hvv,hvb,hvr⟩ := analytic_sqrt_unit (f := d)
    (fun z hz ↦ (hc z hz).sub (((hb z hz).div (ha z hz) (ha₀ z hz)).mul (hb z hz)))
    (fun z hz ↦ hre _ (hd z hz))
  let p (z : E) := u z*(x z+(b z/a z)*y z)
  let q (z : E) := v z*y z
  refine ⟨p,q,fun z hz ↦ (hu z hz).mul ((hx z hz).add (((hb z hz).div (ha z hz) (ha₀ z hz)).mul (hy z hz))),
    fun z hz ↦ (hv z hz).mul (hy z hz),?_⟩
  intro z hz
  have hlin : ‖x z+(b z/a z)*y z‖ ≤ 2*T := by
    apply (norm_add_le ..).trans
    rw [norm_mul]
    linarith [mul_le_of_le_one_left (norm_nonneg (y z)) (hratio z hz),(hxy z hz).1,(hxy z hz).2]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [p,q,mul_pow,huv z hz,hvv z hz,d]
    field_simp [ha₀ z hz]
    ring
  · simp only [p,norm_mul,mul_pow,hub z hz]
    apply (mul_le_mul (hnorm _ _ (hnear z hz).1) (pow_le_pow_left₀ (norm_nonneg _) hlin 2)
      (sq_nonneg _) (by positivity)).trans
    nlinarith [mul_nonneg hcurv.le (sq_nonneg T)]
  · simp only [q,norm_mul,mul_pow,hvb z hz]
    apply (mul_le_mul (hnorm _ _ (hd z hz)) (pow_le_pow_left₀ (norm_nonneg _) (hxy z hz).2 2)
      (sq_nonneg _) (by positivity)).trans
    nlinarith [mul_nonneg hcurv.le (sq_nonneg T)]
  · intro har hbr hcr hxr hyr
    have hr : (b z/a z).im = 0 := by simp [Complex.div_im,har,hbr]
    have hdr : (d z).im = 0 := by simp [d,sub_im,mul_im,hcr,hr,hbr]
    constructor
    · simp [p,mul_im,add_im,hur z hz har,hxr,hr,hyr]
    · simp [q,mul_im,hvr z hz hdr,hyr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
