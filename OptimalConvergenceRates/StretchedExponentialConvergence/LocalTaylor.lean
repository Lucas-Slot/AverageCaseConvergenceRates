import OptimalConvergenceRates.StretchedExponentialConvergence.CosineLift
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.UniformSplit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The exact integrated Hessian identity

The generic second-order identity reuses the repository's scalar integral Taylor
theorem. It applies to the periodic cosine lift at every lifted minimum.
-/

open MeasureTheory Set

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian quadratic form integrated along a line segment. -/
def integratedHessianQuadratic (f : E → ℝ) (z v : E) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1,
    (1 - t) * iteratedFDeriv ℝ 2 f (z + t • v) (fun _ ↦ v)

/-- Taylor's exact second-order integral formula at a stationary point. -/
theorem sub_eq_integratedHessianQuadratic {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z v : E) (hstationary : fderiv ℝ f z = 0) :
    f (z + v) - f z = integratedHessianQuadratic f z v := by
  let line : ℝ → E := fun t ↦ z + t • v
  let φ : ℝ → ℝ := fun t ↦ f (line t)
  let φ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ f (line t) v
  let φ₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ f) (line t) v v
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hdf.fderiv_right (m := 0) (by norm_num)).continuous
  have hline (t : ℝ) : HasDerivAt line v t := by
    convert (hasDerivAt_const (x := t) z).add ((hasDerivAt_id' t).smul_const v) using 1
    all_goals simp
  have hφ₁ (t : ℝ) : HasDerivAt φ (φ₁ t) t := by
    simpa [φ, φ₁, Function.comp_def] using
      ((hf.differentiable (by norm_num) (line t)).hasFDerivAt.comp_hasDerivAt t (hline t))
  have hφ₂ (t : ℝ) : HasDerivAt φ₁ (φ₂ t) t := by
    have hcomp := ((hdf.differentiable (by norm_num) (line t)).hasFDerivAt.comp_hasDerivAt
      t (hline t)).clm_apply (hasDerivAt_const t v)
    simpa [φ₁, φ₂, Function.comp_def] using hcomp
  have hcont : Continuous φ₂ :=
    ((hd2.comp (by fun_prop : Continuous line)).clm_apply continuous_const).clm_apply
      continuous_const
  have hzero : φ₁ 0 = 0 := by simp [φ₁, line, hstationary]
  have htaylor := QuarticConvergence.integralTaylor_two hφ₁ hφ₂ hcont hzero
  simpa [φ, φ₂, line, integratedHessianQuadratic, iteratedFDeriv_two_apply] using htaylor

/-- Every real representative of a global lifted minimum is stationary. -/
theorem periodicCosineLift_fderiv_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℝ) (hz : periodicCosineLift p z = polyMin p) :
    fderiv ℝ (periodicCosineLift p) z = 0 := by
  have hmin : IsMinOn (periodicCosineLift p) Set.univ z := by
    intro y hy
    rw [hz]
    exact polyMin_le_eval p (cosineMap y) (cosineMap_mem_hypercube y)
  exact (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero

/-- The centered lift is exactly its integrated Hessian quadratic near each minimum. -/
theorem periodicCosineLift_sub_min_eq_integratedHessianQuadratic {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (z v : Fin n → ℝ)
    (hz : periodicCosineLift p z = polyMin p) :
    periodicCosineLift p (z + v) - polyMin p =
      integratedHessianQuadratic (periodicCosineLift p) z v := by
  simpa only [hz] using sub_eq_integratedHessianQuadratic
    (contDiff_periodicCosineLift p 2) z v (periodicCosineLift_fderiv_eq_zero p z hz)

end OptimalConvergenceRates.StretchedExponentialConvergence
