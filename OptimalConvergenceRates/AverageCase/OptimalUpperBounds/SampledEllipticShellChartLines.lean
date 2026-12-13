import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordPole

/-! # The real lines corresponding to two wells in a projective chart -/

noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticChartNormal (u : ℂ) (a : ℝ) : ℂ :=
  u*((1-(a:ℂ)*I)/((Real.sqrt (1+a^2):ℝ):ℂ))

theorem elliptic_chart_normal_unit {u : ℂ} (hu : ‖u‖=1) (a : ℝ) :
    ‖ellipticChartNormal u a‖=1 := by
  have H : ‖1-(a:ℂ)*I‖=Real.sqrt (1+a^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    <;> ring
  simp [ellipticChartNormal,norm_mul,hu,norm_div,H,(Real.sqrt_pos.mpr (by positivity : 0 < 1+a^2)).ne',
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem elliptic_chart_normal_eval {u : ℂ} (hu : ‖u‖=1) (a x y : ℝ) :
    (conj (ellipticChartNormal u a)*(u*((x:ℂ)+(y:ℂ)*I))).re =
      (x-a*y)/Real.sqrt (1+a^2) := by
  have hu' : conj u*u=1 := by rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  rw [ellipticChartNormal,map_mul]
  rw [show conj u*conj ((1-(a:ℂ)*I)/(Real.sqrt (1+a^2):ℂ))*(u*((x:ℂ)+y*I)) =
    (conj u*u)*(conj ((1-(a:ℂ)*I)/(Real.sqrt (1+a^2):ℂ))*((x:ℂ)+y*I)) by ring,hu',one_mul]
  simp [map_div,div_mul_eq_mul_div,Complex.mul_re,Complex.mul_im]
  <;> ring

/-- Extends a two-well bound from the affine chart by using the exterior
growth near its omitted direction. The result uses unit real normals. -/
theorem elliptic_chart_two_lines {F : ℂ → ℝ} {u : ℂ} (hu : ‖u‖=1) {D K a b : ℝ} (hK : 0 ≤ K)
    (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (hin : ∀ x ∈ Icc (-D) D, K*(x-a)^2*(x-b)^2 ≤ F (u*((x:ℂ)+I)))
    (hout : ∀ x y : ℝ, D*|y| ≤ |x| → K*‖(x:ℂ)+y*I‖^4 ≤ F (u*((x:ℂ)+y*I))) :
    ∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z : ℂ, K*(conj n*z).re^2*(conj m*z).re^2 ≤ F z := by
  let n := ellipticChartNormal u a
  let m := ellipticChartNormal u b
  have hn := elliptic_chart_normal_unit hu a
  have hm := elliptic_chart_normal_unit hu b
  refine ⟨n,m,hn,hm,?_⟩
  intro z
  let w := conj u*z
  have hu' : u*conj u=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]; norm_num
  have he : u*((w.re:ℂ)+w.im*I)=z := by rw [Complex.re_add_im]; dsimp [w]; rw [←mul_assoc,hu',one_mul]
  have hw : ‖w‖=‖z‖ := by simp [w,norm_mul,hu]
  by_cases ho : D*|w.im| ≤ |w.re|
  · have H := hout w.re w.im ho
    rw [Complex.re_add_im] at he H
    rw [he,hw] at H
    have Hn : |(conj n*z).re| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [n,norm_mul,hn])
    have Hm : |(conj m*z).re| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [m,norm_mul,hm])
    calc _ ≤ K*‖z‖^2*‖z‖^2 := by rw [←sq_abs (conj n*z).re,←sq_abs (conj m*z).re]; gcongr
         _ = K*‖z‖^4 := by ring
         _ ≤ _ := H
  · have hy : w.im ≠ 0 := by intro h; simp [h,abs_nonneg] at ho
    let x := w.re/w.im
    have hx : x ∈ Icc (-D) D := abs_le.mp (by
      rw [show |x| = |w.re|/|w.im| by simp [x,abs_div],div_le_iff₀ (abs_pos.mpr hy)]
      exact le_of_lt (lt_of_not_ge ho))
    have hz : (w.im:ℂ)*(u*((x:ℂ)+I))=z := by
      rw [←he]
      dsimp [x]
      push_cast
      field_simp [hy]
      <;> ring
    have H := mul_le_mul_of_nonneg_left (hin x hx) (pow_nonneg (abs_nonneg w.im) 4)
    rw [show |w.im|^4=w.im^4 by rw [←abs_pow,abs_of_nonneg (by positivity)],←hhom,hz] at H
    have Hq (s : ℝ) : ((w.re-s*w.im)/Real.sqrt (1+s^2))^2 ≤ (w.re-s*w.im)^2 := by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (sq_nonneg (w.re-s*w.im)) (sq_nonneg s)]
    rw [←he,elliptic_chart_normal_eval hu a,elliptic_chart_normal_eval hu b,he]
    calc _ ≤ K*(w.re-a*w.im)^2*(w.re-b*w.im)^2 :=
           mul_le_mul (mul_le_mul_of_nonneg_left (Hq a) hK) (Hq b) (sq_nonneg _) (mul_nonneg hK (sq_nonneg _))
         _ = w.im^4*(K*(x-a)^2*(x-b)^2) := by dsimp [x]; field_simp [hy] <;> ring
         _ ≤ _ := H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
