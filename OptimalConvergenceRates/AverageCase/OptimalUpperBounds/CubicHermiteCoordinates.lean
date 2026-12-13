import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Two transverse planar directions give four independent cubic jet slots.
The exact Hermite determinant controls both value strips and both transverse
derivative strips at a selected vertex. -/

noncomputable section
open Set MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryCubicValue (q : Fin 4 → ℝ) (x y : ℝ) :=
  q 0*x^3 + q 1*x^2*y + q 2*x*y^2 + q 3*y^3

def cubicHermiteMatrix (x y u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x^3, x^2*y, x*y^2, y^3;
     -3*x^2*y, x^3-2*x*y^2, 2*x^2*y-y^3, 3*x*y^2;
     u^3, u^2*v, u*v^2, v^3;
     -3*u^2*v, u^3-2*u*v^2, 2*u^2*v-v^3, 3*u*v^2]

theorem cubicHermiteMatrix_values (q : Fin 4 → ℝ) (x y u v : ℝ) :
    let a := (cubicHermiteMatrix x y u v).mulVec q
    a 0 = binaryCubicValue q x y ∧
    HasDerivAt (fun t : ℝ ↦ binaryCubicValue q (x-t*y) (y+t*x)) (a 1) 0 ∧
    a 2 = binaryCubicValue q u v ∧
    HasDerivAt (fun t : ℝ ↦ binaryCubicValue q (u-t*v) (v+t*u)) (a 3) 0 := by
  intro a
  have H (X Y : ℝ) : HasDerivAt (fun t : ℝ ↦ binaryCubicValue q (X-t*Y) (Y+t*X))
      ((-3*X^2*Y)*q 0 + (X^3-2*X*Y^2)*q 1 + (2*X^2*Y-Y^3)*q 2 + 3*X*Y^2*q 3) 0 := by
    unfold binaryCubicValue
    have ha : HasDerivAt (fun t : ℝ ↦ X-t*Y) (0-Y) 0 :=
      (hasDerivAt_const _ _).sub (hasDerivAt_mul_const Y)
    have hb : HasDerivAt (fun t : ℝ ↦ Y+t*X) (0+X) 0 :=
      (hasDerivAt_const _ _).add (hasDerivAt_mul_const X)
    have h₀ := (ha.pow 3).const_mul (q 0)
    have h₁ := ((ha.pow 2).const_mul (q 1)).mul hb
    have h₂ := (ha.const_mul (q 2)).mul (hb.pow 2)
    have h₃ := (hb.pow 3).const_mul (q 3)
    convert! (((h₀.add h₁).add h₂).add h₃) using 1 <;> norm_num [Pi.pow_apply] <;> ring
  dsimp only [a]
  simp [cubicHermiteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, binaryCubicValue] at H ⊢
  exact ⟨by ring,by convert! H x y using 1 <;> ring,by ring,by convert! H u v using 1 <;> ring⟩

theorem cubicHermiteMatrix_det (x y u v : ℝ) :
    (cubicHermiteMatrix x y u v).det = (x^2+y^2)*(u^2+v^2)*(x*v-y*u)^4 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,cubicHermiteMatrix]
  norm_num [Fin.succAbove,Fin.insertNth,Matrix.of_apply]
  <;> ring

theorem cubicHermite_volume (x y u v : ℝ) (hx : x^2+y^2 = 1) (hu : u^2+v^2 = 1)
    (ht : x*v-y*u ≠ 0) (E : Set (Fin 4 → ℝ)) :
    volume ((cubicHermiteMatrix x y u v).mulVec ⁻¹' E) = ENNReal.ofReal ((x*v-y*u)^4)⁻¹ * volume E := by
  let L := (cubicHermiteMatrix x y u v).toLin'
  have hd : L.det = (x*v-y*u)^4 := by simp [L,LinearMap.det_toLin',cubicHermiteMatrix_det,hx,hu]
  change volume (L ⁻¹' E) = _
  rw [Measure.addHaar_preimage_linearMap volume (hd ▸ pow_ne_zero 4 ht),hd,abs_of_nonneg (by positivity)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
