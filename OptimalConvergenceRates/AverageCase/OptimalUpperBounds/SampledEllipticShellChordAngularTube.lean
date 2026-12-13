import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordLaurentChart

/-! # Angular Cauchy control from a single holomorphic error on the unit annulus -/

noncomputable section
open Set Metric Complex Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_projective_angular_error (D : ℂ → ℝ) (E : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ (r : ℝ) (z : ℂ), D ((r:ℂ)*z)=r^4*D z)
    (hE : ∀ z : ℂ, z≠0 → ‖z‖<64 → ‖z⁻¹‖<64 → AnalyticAt ℂ E z ∧ ‖E z‖≤M)
    (hreal : ∀ z : ℂ, ‖z‖=1 → D z=(E z).re) {u : ℂ} (hu : ‖u‖=1) :
    ∃ V : ℂ → ℂ, (∀ x ∈ Icc (-24:ℝ) 24, DiffContOnCl ℂ V (ball (x:ℂ) (1/4))) ∧
      (∀ x ∈ Icc (-24:ℝ) 24, ∀ z ∈ sphere (x:ℂ) (1/4), ‖V z‖ ≤ 490000*M) ∧
      ∀ x : ℝ, D (u*((x:ℂ)+I))=(V x).re := by
  let V (z : ℂ) := (1+z^2)^2*E (ellipticChartDirection u z)
  have H (x : ℝ) (hx : x ∈ Icc (-24:ℝ) 24) (z : ℂ) (hz : z ∈ closedBall (x:ℂ) (1/4:ℝ)) :
      AnalyticAt ℂ V z ∧ ‖V z‖ ≤ 490000*M := by
    have H₀ := mem_closedBall_iff_norm.mp hz
    have hx₀ : ‖(x:ℂ)‖ ≤ 24 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact hx
    have H₁ : ‖z‖<26 := by linarith only [norm_sub_norm_le z (x:ℂ),H₀,hx₀]
    have H₂ : |z.im|<1/2 := by
      have hh := (Complex.abs_im_le_norm (z-(x:ℂ))).trans H₀
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hh
      linarith only [hh]
    obtain ⟨ha,hn,hb,hc⟩ := elliptic_chart_direction_annulus hu H₁ H₂
    obtain ⟨hd,he⟩ := hE _ hn hb hc
    refine ⟨((analyticAt_const.add (analyticAt_id.pow 2)).pow 2).mul (hd.comp ha),?_⟩
    have hL : ‖(1:ℂ)+z^2‖ ≤ 700 := (norm_add_le ..).trans (by
      rw [norm_one,norm_pow]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg z) H₁.le 2])
    calc ‖V z‖ = ‖(1:ℂ)+z^2‖^2*‖E (ellipticChartDirection u z)‖ := by simp [V]
         _ ≤ 700^2*M := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL 2) he (norm_nonneg _) (by norm_num)
         _ = _ := by norm_num
  refine ⟨V,?_,fun x hx z hz ↦ (H x hx z (sphere_subset_closedBall hz)).2,?_⟩
  · intro x hx
    constructor
    · exact fun z hz ↦ (H x hx z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
    · rw [closure_ball (x:ℂ) (by norm_num : (1/4:ℝ)≠0)]
      exact fun z hz ↦ (H x hx z hz).1.continuousAt.continuousWithinAt
  · intro x
    obtain ⟨hn,hs⟩ := elliptic_chart_direction_real u hu x
    rw [← hs,hD,hreal _ hn]
    have hc : (1+(x:ℂ)^2)^2=((Real.sqrt (1+x^2)^4:ℝ):ℂ) := by
      norm_cast
      rw [show Real.sqrt (1+x^2)^4=(Real.sqrt (1+x^2)^2)^2 by ring,Real.sq_sqrt (by positivity)]
    simp only [V,hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
