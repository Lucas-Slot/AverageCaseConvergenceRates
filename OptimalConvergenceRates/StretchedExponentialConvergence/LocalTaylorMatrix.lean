import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylor
import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarTriangularFactor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The integrated Hessian matrix and exact local factors

The second-order Taylor coefficient is the integral of the bilinear Hessian along a
segment. Its coordinate matrix is symmetric and inherits half the segment's quadratic
lower and upper bounds. The existing scalar triangular rows then give exact local squares.
-/

open Matrix Finset Set MeasureTheory
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

variable {n : ℕ}

/-- Coordinate matrix of a continuous bilinear form on real coordinate space. -/
def bilinearMatrix (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ A (Pi.single i 1) (Pi.single j 1)

theorem dotProduct_bilinearMatrix_mulVec
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (v w : Fin n → ℝ) :
    dotProduct v ((bilinearMatrix A).mulVec w) = A v w := by
  have hexpand (L : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
      L x = ∑ i, x i * L (Pi.single i 1) := by
    rw [congrArg L (pi_eq_sum_univ' x), map_sum]
    simp only [map_smul, smul_eq_mul]
  have hv := hexpand (A.flip w) v
  simp only [ContinuousLinearMap.flip_apply] at hv
  rw [hv]
  simp only [dotProduct, Matrix.mulVec, bilinearMatrix]
  apply sum_congr rfl
  intro i hi
  rw [hexpand (A (Pi.single i 1)) w]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

/-- The Hessian matrix in the standard coordinate basis. -/
def hessianMatrix (f : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  bilinearMatrix (fderiv ℝ (fderiv ℝ f) z)

@[simp] theorem hessianMatrix_apply (f : (Fin n → ℝ) → ℝ)
    (z : Fin n → ℝ) (i j : Fin n) :
    hessianMatrix f z i j =
      fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := rfl

theorem dotProduct_hessianMatrix_mulVec (f : (Fin n → ℝ) → ℝ) (z v w : Fin n → ℝ) :
    dotProduct v ((hessianMatrix f z).mulVec w) = fderiv ℝ (fderiv ℝ f) z v w :=
  dotProduct_bilinearMatrix_mulVec _ _ _

theorem hessianMatrix_isHermitian {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Fin n → ℝ) : (hessianMatrix f z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simpa only [hessianMatrix_apply, star_id_of_comm] using
    (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (Pi.single j 1) (Pi.single i 1)

theorem continuous_second_fderiv {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

/-- The bilinear Taylor coefficient before choosing coordinates. -/
def integratedHessianBilinear (f : (Fin n → ℝ) → ℝ) (z v : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (1 - t) • fderiv ℝ (fderiv ℝ f) (z + t • v)

/-- The matrix of the integrated Hessian, with Taylor weight `1 - t`. -/
def integratedHessianMatrix (f : (Fin n → ℝ) → ℝ) (z v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := bilinearMatrix (integratedHessianBilinear f z v)

theorem continuous_integratedHessian_integrand {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) (z + t • v)) :=
  (continuous_const.sub continuous_id).smul
    ((continuous_second_fderiv hf).comp (by fun_prop))

theorem integratedHessianBilinear_apply {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (z v u w : Fin n → ℝ) :
    integratedHessianBilinear f z v u w =
      ∫ t in Icc (0 : ℝ) 1, (1 - t) * fderiv ℝ (fderiv ℝ f) (z + t • v) u w := by
  have hcont := continuous_integratedHessian_integrand hf z v
  have hint : IntegrableOn
      (fun t : ℝ ↦ (1 - t) • fderiv ℝ (fderiv ℝ f) (z + t • v)) (Icc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hintu : IntegrableOn
      (fun t : ℝ ↦ ((1 - t) • fderiv ℝ (fderiv ℝ f) (z + t • v)) u) (Icc (0 : ℝ) 1) :=
    (hcont.clm_apply continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  unfold integratedHessianBilinear
  rw [ContinuousLinearMap.integral_apply hint u, ContinuousLinearMap.integral_apply hintu w]
  rfl

theorem integratedHessianMatrix_apply {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (z v : Fin n → ℝ) (i j : Fin n) :
    integratedHessianMatrix f z v i j =
      ∫ t in Icc (0 : ℝ) 1, (1 - t) * hessianMatrix f (z + t • v) i j :=
  integratedHessianBilinear_apply hf z v _ _

theorem dotProduct_integratedHessianMatrix_mulVec {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v u w : Fin n → ℝ) :
    dotProduct u ((integratedHessianMatrix f z v).mulVec w) =
      ∫ t in Icc (0 : ℝ) 1,
        (1 - t) * dotProduct u ((hessianMatrix f (z + t • v)).mulVec w) := by
  rw [show dotProduct u ((integratedHessianMatrix f z v).mulVec w) =
    integratedHessianBilinear f z v u w from dotProduct_bilinearMatrix_mulVec _ _ _]
  rw [integratedHessianBilinear_apply hf]
  simp only [dotProduct_hessianMatrix_mulVec]

theorem integratedHessianMatrix_isHermitian {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v : Fin n → ℝ) :
    (integratedHessianMatrix f z v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_id_of_comm, integratedHessianMatrix_apply hf]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simpa only [hessianMatrix_apply] using
    congrArg (fun q : ℝ ↦ (1 - t) * q)
      (((hf.contDiffAt (x := z + t • v)).isSymmSndFDerivAt (by norm_num)).eq
        (Pi.single j 1) (Pi.single i 1))

theorem dotProduct_integratedHessianMatrix_self {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v : Fin n → ℝ) :
    dotProduct v ((integratedHessianMatrix f z v).mulVec v) =
      integratedHessianQuadratic f z v := by
  rw [dotProduct_integratedHessianMatrix_mulVec hf]
  simp only [dotProduct_hessianMatrix_mulVec, integratedHessianQuadratic,
    iteratedFDeriv_two_apply]

private theorem integral_taylorWeight :
    (∫ t in Icc (0 : ℝ) 1, (1 - t)) = (1 / 2 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - x) x := by
    convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1
    · funext y
      simp [id]
    · simp [id]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  norm_num at h ⊢
  exact h

/-- Integrating a segment of Hessians preserves the quadratic interval with factor one half. -/
theorem integratedHessianMatrix_hasQuadraticBounds {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v : Fin n → ℝ) {lo hi : ℝ}
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1,
      Matrix.HasQuadraticBounds lo hi (hessianMatrix f (z + t • v))) :
    Matrix.HasQuadraticBounds (lo / 2) (hi / 2) (integratedHessianMatrix f z v) := by
  refine ⟨integratedHessianMatrix_isHermitian hf z v, ?_⟩
  intro w
  have hint : IntegrableOn (fun t : ℝ ↦
      (1 - t) * dotProduct w ((hessianMatrix f (z + t • v)).mulVec w)) (Icc (0 : ℝ) 1) := by
    have hcont := ((continuous_integratedHessian_integrand hf z v).clm_apply
      (continuous_const (y := w))).clm_apply (continuous_const (y := w))
    simp only [_root_.smul_apply, smul_eq_mul] at hcont
    simpa only [dotProduct_hessianMatrix_mulVec] using
      hcont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc
  have hconst (c : ℝ) : IntegrableOn
      (fun t : ℝ ↦ (1 - t) * (c * dotProduct w w)) (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc
  have hintegral (c : ℝ) :
      (∫ t in Icc (0 : ℝ) 1, (1 - t) * (c * dotProduct w w)) =
        (c / 2) * dotProduct w w := by
    rw [integral_mul_const, integral_taylorWeight]
    ring
  rw [dotProduct_integratedHessianMatrix_mulVec hf]
  constructor
  · rw [← hintegral lo]
    apply setIntegral_mono_on (hconst lo) hint measurableSet_Icc
    intro t ht
    exact mul_le_mul_of_nonneg_left ((hsegment t ht).2 w).1 (sub_nonneg.mpr ht.2)
  · rw [← hintegral hi]
    apply setIntegral_mono_on hint (hconst hi) measurableSet_Icc
    intro t ht
    exact mul_le_mul_of_nonneg_left ((hsegment t ht).2 w).2 (sub_nonneg.mpr ht.2)

/-- At a stationary point, the triangular rows of the integrated Hessian give exact squares. -/
theorem sub_eq_sum_triangularRows {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (z v : Fin n → ℝ) (hstationary : fderiv ℝ f z = 0) {lo hi a : ℝ}
    (ha : 0 < a) (hamargin : 2 * a ≤ lo)
    (hR : Matrix.HasQuadraticBounds lo hi (integratedHessianMatrix f z v)) :
    f (z + v) - f z =
      ∑ r : Fin n,
        (dotProduct (scalarTriangularRows n a (integratedHessianMatrix f z) r v) v) ^ 2 := by
  rw [sub_eq_integratedHessianQuadratic hf z v hstationary,
    ← dotProduct_integratedHessianMatrix_self hf z v]
  exact scalarTriangularRows_exact n ha hamargin (integratedHessianMatrix f z) v hR v

/-- Segment Hessian bounds suffice for the exact local triangular square decomposition. -/
theorem sub_eq_sum_triangularRows_of_segmentBounds {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (z v : Fin n → ℝ) (hstationary : fderiv ℝ f z = 0)
    {lo hi a : ℝ} (ha : 0 < a) (hamargin : 2 * a ≤ lo / 2)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1,
      Matrix.HasQuadraticBounds lo hi (hessianMatrix f (z + t • v))) :
    f (z + v) - f z =
      ∑ r : Fin n,
        (dotProduct (scalarTriangularRows n a (integratedHessianMatrix f z) r v) v) ^ 2 :=
  sub_eq_sum_triangularRows hf z v hstationary ha hamargin
    (integratedHessianMatrix_hasQuadraticBounds hf z v hsegment)

/-- Exact local squares for the centered periodic cosine lift at a minimizing representative. -/
theorem periodicCosineLift_sub_min_eq_sum_triangularRows
    (p : MvPolynomial (Fin n) ℝ) (z v : Fin n → ℝ)
    (hz : periodicCosineLift p z = polyMin p) {lo hi a : ℝ} (ha : 0 < a)
    (hamargin : 2 * a ≤ lo)
    (hR : Matrix.HasQuadraticBounds lo hi
      (integratedHessianMatrix (periodicCosineLift p) z v)) :
    periodicCosineLift p (z + v) - polyMin p =
      ∑ r : Fin n, (dotProduct (scalarTriangularRows n a
        (integratedHessianMatrix (periodicCosineLift p) z) r v) v) ^ 2 := by
  simpa only [hz] using sub_eq_sum_triangularRows (contDiff_periodicCosineLift p 2) z v
    (periodicCosineLift_fderiv_eq_zero p z hz) ha hamargin hR

end OptimalConvergenceRates.StretchedExponentialConvergence
