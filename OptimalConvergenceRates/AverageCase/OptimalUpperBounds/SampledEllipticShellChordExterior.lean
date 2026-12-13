import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordPole

/-! # Exterior control in the projective chord chart -/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticHomogeneousChordModel (a : ℝ) (c k z : ℂ) : ℝ :=
  a*‖z‖^4+(c*z^2).re*‖z‖^2+(k*z^4).re

private theorem elliptic_phase_square (z : ℂ) :
    ‖z^2-((‖z‖^2:ℝ):ℂ)‖ = 2*|z.im| * ‖z‖ := by
  have H : z-conj z = ((2*z.im:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have h : ((‖z‖^2:ℝ):ℂ) = z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [h,show z^2-z*conj z=z*(z-conj z) by ring,H,norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem elliptic_phase_fourth (z : ℂ) :
    ‖z^4-((‖z‖^4:ℝ):ℂ)‖ ≤ 4*|z.im| * ‖z‖^3 := by
  let k := ((‖z‖^2:ℝ):ℂ)
  have he : z^4-((‖z‖^4:ℝ):ℂ)=(z^2-k)*(z^2+k) := by dsimp [k]; push_cast; ring
  have hk : ‖k‖ = ‖z‖^2 := by simp [k,abs_of_nonneg (sq_nonneg ‖z‖)]
  rw [he,norm_mul]
  have H : ‖z^2+k‖ ≤ 2*‖z‖^2 := (norm_add_le ..).trans_eq (by rw [norm_pow,hk]; ring)
  calc _ ≤ (2*|z.im| * ‖z‖)*(2*‖z‖^2) := mul_le_mul (elliptic_phase_square z).le H (norm_nonneg _) (by positivity)
       _ = _ := by ring

/-- Only the angular coefficients enter the variation away from the pole.
The unconstrained radial constant cancels identically. -/
theorem elliptic_projective_pole_variation (a : ℝ) (c k u z : ℂ) (hu : ‖u‖=1) :
    |ellipticHomogeneousChordModel a c k (u*z)-ellipticChordModel a c k u*‖z‖^4| ≤
      6*max ‖c‖ ‖k‖*|z.im| * ‖z‖^3 := by
  let E₂ := c*u^2*(z^2-((‖z‖^2:ℝ):ℂ))
  let E₄ := k*u^4*(z^4-((‖z‖^4:ℝ):ℂ))
  have h₂ : |E₂.re| ≤ ‖c‖*(2*|z.im| * ‖z‖) := (Complex.abs_re_le_norm _).trans_eq (by
    simp only [E₂,norm_mul,norm_pow,hu,one_pow,mul_one,elliptic_phase_square])
  have h₄ : |E₄.re| ≤ ‖k‖*(4*|z.im| * ‖z‖^3) := (Complex.abs_re_le_norm _).trans (by
    simp only [E₄,norm_mul,norm_pow,hu,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_left (elliptic_phase_fourth z) (norm_nonneg _))
  have he : ellipticHomogeneousChordModel a c k (u*z)-ellipticChordModel a c k u*‖z‖^4 =
      E₂.re*‖z‖^2+E₄.re := by
    have hr (v : ℂ) (s : ℝ) : (v*(s:ℂ)).re = v.re*s := by simp [Complex.mul_re]
    simp only [E₂,E₄,ellipticHomogeneousChordModel,ellipticChordModel,norm_mul,hu,one_mul,mul_sub,
      Complex.sub_re,hr,mul_pow,←mul_assoc]
    ring
  rw [he]
  calc _ ≤ |E₂.re*‖z‖^2|+|E₄.re| := abs_add_le ..
       _ ≤ (max ‖c‖ ‖k‖*(2*|z.im| * ‖z‖))*‖z‖^2+max ‖c‖ ‖k‖*(4*|z.im| * ‖z‖^3) := by
         rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
         exact add_le_add (mul_le_mul_of_nonneg_right (h₂.trans (by gcongr; exact le_max_left ..)) (sq_nonneg _))
           (h₄.trans (by gcongr; exact le_max_right ..))
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
