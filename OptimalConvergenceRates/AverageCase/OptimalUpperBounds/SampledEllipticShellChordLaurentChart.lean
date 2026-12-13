import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! # The holomorphic Laurent parameter on a fixed projective chart tube -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChartDirection (u z : ℂ) : ℂ := u*(z+I)/(1+z^2).sqrt

/-- The projective chord chart has a uniform holomorphic unit-direction parameter.
Its reciprocal is bounded on the same complex neighborhood of the real chart. -/
theorem elliptic_chart_direction_annulus {u z : ℂ} (hu : ‖u‖=1) (hz : ‖z‖<26)
    (hi : |z.im|<1/2) : AnalyticAt ℂ (ellipticChartDirection u) z ∧ ellipticChartDirection u z≠0 ∧
      ‖ellipticChartDirection u z‖<64 ∧ ‖(ellipticChartDirection u z)⁻¹‖<64 := by
  let L : ℂ → ℂ := fun z ↦ 1+z^2
  have hre : 3/4 < (L z).re := by
    simp only [L,pow_two,Complex.add_re,Complex.one_re,Complex.mul_re]
    obtain ⟨hl,hh⟩ := abs_lt.mp hi
    nlinarith only [sq_nonneg z.re,mul_pos (sub_pos.mpr hh) (by linarith only [hl] : 0 < 1/2+z.im)]
  have hs : AnalyticAt ℂ (fun z ↦ (L z).sqrt) z :=
    (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith : 0 < (L z).re))))).comp
      (analyticAt_const.add (analyticAt_id.pow 2))
  have hsquad := principal_sqrt_sq (L z)
  have hnorm : ‖(L z).sqrt‖^2=‖L z‖ := by rw [← norm_pow,hsquad]
  have hr : 1/2 < ‖(L z).sqrt‖ := by
    nlinarith only [hre,hnorm,Complex.re_le_norm (L z),norm_nonneg (L z).sqrt]
  have hn : (L z).sqrt ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hpos : 0 < ‖(L z).sqrt‖ := norm_pos_iff.mpr hn
  have hplus : ‖z+I‖<27 := (norm_add_le ..).trans_lt (by simpa using (by linarith only [hz] : ‖z‖+1<27))
  have hminus : ‖z-I‖<27 := (norm_sub_le ..).trans_lt (by simpa using (by linarith only [hz] : ‖z‖+1<27))
  have invchart : (ellipticChartDirection u z)⁻¹=conj u*(z-I)/(L z).sqrt := by
    have H : u*conj u=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
    have hprod : (z+I)*(z-I)=L z := by dsimp [L]; linear_combination -Complex.I_sq
    apply inv_eq_of_mul_eq_one_right
    dsimp only [ellipticChartDirection]
    change (u*(z+I)/(L z).sqrt)*(conj u*(z-I)/(L z).sqrt)=1
    field_simp [hn]
    linear_combination (z+I)*(z-I)*H+hprod-hsquad
  have hzi : z+I≠0 := by
    intro h
    have H := congrArg Complex.im h
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at H
    linarith only [H,(abs_lt.mp hi).1]
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  refine ⟨(analyticAt_const.mul (analyticAt_id.add analyticAt_const)).div hs hn,
    div_ne_zero (mul_ne_zero hu₀ hzi) hn,?_,?_⟩
  · rw [ellipticChartDirection,norm_div,norm_mul,hu,one_mul]
    exact (div_lt_iff₀ hpos).mpr (by linarith only [hr,hplus])
  · rw [invchart,norm_div,norm_mul,Complex.norm_conj,hu,one_mul]
    exact (div_lt_iff₀ hpos).mpr (by linarith only [hr,hminus])

theorem elliptic_chart_direction_real (u : ℂ) (hu : ‖u‖=1) (x : ℝ) :
    ‖ellipticChartDirection u (x:ℂ)‖=1 ∧
    ((Real.sqrt (1+x^2):ℝ):ℂ)*ellipticChartDirection u (x:ℂ)=u*((x:ℂ)+I) := by
  let r := Real.sqrt (1+x^2)
  have hs : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hc : (1+(x:ℂ)^2).sqrt=(r:ℂ) := by
    have he : 1+(x:ℂ)^2=((1+x^2:ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.sqrt_of_nonneg (by exact_mod_cast (show (0:ℝ) ≤ 1+x^2 by positivity))]
    rfl
  have H : ‖(x:ℂ)+I‖^2 = r^2 := by
    rw [← Complex.normSq_eq_norm_sq,Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)]
    simp [Complex.normSq_apply]; ring
  have he : ‖(x:ℂ)+I‖=r := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp H
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [ellipticChartDirection,hc]
  exact ⟨by rw [norm_div,norm_mul,hu,one_mul,he,Complex.norm_real,Real.norm_of_nonneg hs.le,div_self hs.ne'],
    by field_simp <;> dsimp only [r] <;> ring⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
