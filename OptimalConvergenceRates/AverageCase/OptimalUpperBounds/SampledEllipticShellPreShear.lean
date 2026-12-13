import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChartRows

/-! # Cubic coordinates before the quartic normalizing shear -/

noncomputable section
open Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Raw cubic coefficients after `(x,y) ↦ (a*x+b*y,c*y)`. -/
def ellipticCubicShear (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a^3,0,0,0; 3*a^2*b,a^2*c,0,0; 3*a*b^2,2*a*b*c,a*c^2,0; b^3,b^2*c,b*c^2,c^3]

def ellipticCubicBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,1,0; 0,3,0,1; -3,0,1,0; 0,-1,0,1]

theorem ellipticCubicShear_det (a b c : ℝ) : (ellipticCubicShear a b c).det = (a*c)^6 := by
  have H : (ellipticCubicShear a b c).IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | simp [ellipticCubicShear]
  rw [Matrix.det_of_isLowerTriangular _ H]
  simp [Fin.prod_univ_succ,ellipticCubicShear]
  ring

theorem ellipticCubicBasis_det : ellipticCubicBasis.det = 16 := by
  norm_num [ellipticCubicBasis,Matrix.det_succ_row_zero,Matrix.submatrix,Fin.sum_univ_succ,Fin.succAbove]

/-- At fixed pre-shear frame the Jacobian of the four original cubic
coordinates is independent of the two trace widths and the harmonic values. -/
theorem elliptic_pre_shear_cubic_det (a b c : ℝ) :
    (ellipticCubicShear a b c * ellipticCubicBasis).det = 16*(a*c)^6 := by
  rw [Matrix.det_mul,ellipticCubicShear_det,ellipticCubicBasis_det,mul_comm]

/-- For an originally harmonic cubic, the two post-shear traces contain a
factor from the original cubic and a factor from the change of frame. -/
theorem elliptic_harmonic_cubic_trace_identity (d s A B : ℝ) :
    let r := (ellipticCubicShear d s 1 * ellipticCubicBasis).mulVec ![A,B,0,0]
    (3*r 0+r 2)/4 = 3*d*(A*(d^2-1+s^2)+2*B*s)/4 ∧
    (r 1+3*r 3)/4 = 3*(A*s*(d^2+s^2-3)+B*(d^2-1+3*s^2))/4 := by
  intro r
  simp [r,Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,ellipticCubicShear,
    ellipticCubicBasis,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_succ]
  <;> constructor <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
