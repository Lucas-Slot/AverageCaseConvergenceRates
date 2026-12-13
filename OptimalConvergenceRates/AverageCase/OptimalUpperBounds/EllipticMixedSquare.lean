import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticMatrixSquares

/-! A quadratic and a cubic monomial with different positive coefficient scales
absorb a mixed analytic term of the geometric mean size. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem analytic_mixed_square_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g x y : E → ℂ)
    (hg : AnalyticOnNhd ℂ g U) (hx : AnalyticOnNhd ℂ x U) (hy : AnalyticOnNhd ℂ y U)
    (hsmall : ∀ z ∈ U, ‖g z‖ ≤ Real.sqrt a * Real.sqrt b/4)
    (hxy : ∀ z ∈ U, ‖x z‖ ≤ 1 ∧ ‖y z‖ ≤ 1) :
    ∃ p q : E → ℂ, AnalyticOnNhd ℂ p U ∧ AnalyticOnNhd ℂ q U ∧ ∀ z ∈ U,
      p z^2+q z^2 = (a:ℂ)*x z^2 + g z*x z*y z + (b:ℂ)*y z^2 ∧
      ‖p z‖^2 ≤ 5*(Real.sqrt a+Real.sqrt b)^2 ∧ ‖q z‖^2 ≤ 5*(Real.sqrt a+Real.sqrt b)^2 ∧
      ((g z).im=0 → (x z).im=0 → (y z).im=0 → (p z).im=0 ∧ (q z).im=0) := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hB : 0 < B := Real.sqrt_pos.mpr hb
  have hA₂ : (A:ℂ)^2 = (a:ℂ) := by exact_mod_cast Real.sq_sqrt ha.le
  have hB₂ : (B:ℂ)^2 = (b:ℂ) := by exact_mod_cast Real.sq_sqrt hb.le
  let G (z : E) := g z / ((2*A*B:ℝ):ℂ)
  let X (z : E) := (A:ℂ)*x z
  let Y (z : E) := (B:ℂ)*y z
  have hG (z) (hz : z ∈ U) : ‖G z‖ ≤ 1/8 := by
    rw [show ‖G z‖ = ‖g z‖/(2*A*B) by simp only [G,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*A*B)]]
    apply (div_le_iff₀ (by positivity)).mpr
    exact (hsmall z hz).trans_eq (by dsimp only [A,B]; ring)
  obtain ⟨p,q,hp,hq,H⟩ := analytic_binary_matrix_squares (curv := 1) zero_lt_one
    (show 0 ≤ A+B by positivity) (fun _ ↦ 1) G (fun _ ↦ 1) X Y
    (fun _ _ ↦ analyticAt_const) (fun z hz ↦ (hg z hz).div_const) (fun _ _ ↦ analyticAt_const)
    (fun z hz ↦ analyticAt_const.mul (hx z hz)) (fun z hz ↦ analyticAt_const.mul (hy z hz))
    (fun z hz ↦ ⟨by norm_num,hG z hz,by norm_num⟩) (by
      intro z hz
      simp only [X,Y,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA.le,Real.norm_of_nonneg hB.le]
      exact ⟨(mul_le_of_le_one_right hA.le (hxy z hz).1).trans (le_add_of_nonneg_right hB.le),
        (mul_le_of_le_one_right hB.le (hxy z hz).2).trans (le_add_of_nonneg_left hA.le)⟩)
  refine ⟨p,q,hp,hq,?_⟩
  intro z hz
  obtain ⟨he,hp',hq',hr⟩ := H z hz
  refine ⟨?_,by simpa only [mul_one] using hp',by simpa only [mul_one] using hq',?_⟩
  · rw [he,← hA₂,← hB₂]
    dsimp only [G,X,Y]
    push_cast
    field_simp [show (A:ℂ) ≠ 0 by exact_mod_cast hA.ne',show (B:ℂ) ≠ 0 by exact_mod_cast hB.ne']
    <;> ring
  · intro hgr hxr hyr
    exact hr (by simp) (by simp [G,Complex.div_im,hgr]) (by simp)
      (by simp [X,Complex.mul_im,hxr]) (by simp [Y,Complex.mul_im,hyr])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
