import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagBoxes
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Volume of the elliptic normal coordinates at a fixed center

The shear and vertical scale act on each homogeneous Taylor polynomial by
`(x,y) ↦ (x+s*y,d*y)`. The first three chart parameters are the radial quartic
amplitude and the two frame parameters. All other parameters are the measured
quartic, cubic, quadratic and slope slots. -/

noncomputable section

open Set Metric MeasureTheory Matrix
open scoped ENNReal

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Raw monomial coefficients, in increasing degree from two through four, then
the two affine slopes. Each homogeneous row starts with its highest power of x. -/
def ellipticJetChart (w : Fin 14 → ℝ) : Fin 14 → ℝ :=
  let s := w 1
  let d := w 2
  let A := w 0 + w 3
  let B := 4 * w 4
  let C := 2 * w 0 - 6 * w 3
  let a := w 5 + w 7
  let b := 3 * w 6 + w 8
  let c := -3 * w 5 + w 7
  let e := -w 6 + w 8
  let h := w 11 + w 9
  let k := 2 * w 10
  let l := w 11 - w 9
  ![h, 2*h*s+k*d, h*s^2+k*s*d+l*d^2,
    a, 3*a*s+b*d, 3*a*s^2+2*b*s*d+c*d^2, a*s^3+b*s^2*d+c*s*d^2+e*d^3,
    A, 4*A*s+B*d, 6*A*s^2+3*B*s*d+C*d^2,
    4*A*s^3+3*B*s^2*d+2*C*s*d^2-B*d^3, A*s^4+B*s^3*d+C*s^2*d^2-B*s*d^3+A*d^4,
    w 12, w 12*s+w 13*d]

theorem contDiff_ellipticJetChart : ContDiff ℝ 1 ellipticJetChart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [ellipticJetChart] <;> fun_prop

/-- The area inequality on a bounded coordinate chart only needs an upper bound
for the Jacobian of the reconstruction map, including at a singular parameter. -/
private theorem elliptic_image_le {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : ContDiff ℝ 1 f) (D : ℝ) : ∃ J : ℝ, 0 < J ∧ ∀ S : Set (Fin n → ℝ),
    MeasurableSet S → S ⊆ closedBall 0 D →
    volume (f '' S) ≤ ENNReal.ofReal J * volume S := by
  have hd : Continuous (fun x ↦ (fderiv ℝ f x).det) :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0 : Fin n → ℝ) D).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 1 J,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro S hS hSD
  calc
    volume (f '' S) ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ f x).det| ∂volume :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hS
        fun x _ ↦ ((hf.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (max 1 J) ∂volume := by
      apply setLIntegral_mono' hS
      intro x hx
      exact ENNReal.ofReal_le_ofReal ((hJ x (hSD hx)).trans (le_max_right ..))
    _ = _ := setLIntegral_const _ _

/-- Parameter box for harmonic quartic, harmonic cubic, cubic trace,
traceless quadratic, radial quadratic and the two slopes, respectively. -/
def ellipticJetWidths (D w₄ w₃ δ w₂ a w₁ : ℝ) : Fin 14 → ℝ :=
  ![D,D,D,w₄,w₄,w₃,w₃,δ,δ,w₂,w₂,a,w₁,w₁]

/-- At each fixed center the small cubic trace components cost `δ²`.
The frame and positive quartic amplitude contribute to the uniform constant. -/
theorem elliptic_jet_chart_volume (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ w₄ w₃ δ w₂ a w₁ : ℝ,
      0 ≤ w₄ → 0 ≤ w₃ → 0 ≤ δ → 0 ≤ w₂ → 0 ≤ a → 0 ≤ w₁ →
      volume (ellipticJetChart '' (closedBall 0 D ∩
        rectangularBox (ellipticJetWidths D w₄ w₃ δ w₂ a w₁))) ≤
        ENNReal.ofReal (C * w₄^2 * w₃^2 * δ^2 * w₂^2 * a * w₁^2) := by
  obtain ⟨J,hJ,H⟩ := elliptic_image_le ellipticJetChart contDiff_ellipticJetChart D
  refine ⟨J*2^14*D^3,by positivity,?_⟩
  intro w₄ w₃ δ w₂ a w₁ h₄ h₃ hδ h₂ ha h₁
  let w := ellipticJetWidths D w₄ w₃ δ w₂ a w₁
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,ellipticJetWidths] <;> positivity
  have hm : volume (rectangularBox w) = ENNReal.ofReal (∏ i, (2 * w i)) := by
    rw [← rectangularBox_volume w hw]
    symm
    apply ofReal_measureReal
    exact (isCompact_Icc.measure_lt_top).ne
  calc
    _ ≤ ENNReal.ofReal J * volume (closedBall 0 D ∩ rectangularBox w) :=
      H _ (measurableSet_closedBall.inter measurableSet_Icc) inter_subset_left
    _ ≤ ENNReal.ofReal J * volume (rectangularBox w) :=
      mul_le_mul_right (measure_mono inter_subset_right) _
    _ = _ := by
      rw [hm,← ENNReal.ofReal_mul hJ.le]
      congr 1
      simp [Fin.prod_univ_succ,w,ellipticJetWidths]
      <;> ring


/-- The measured nonlinear outputs in the order of `binaryJetPowers`, with
the affine slope variables omitted before their conditional area is measured. -/
def ellipticNonlinearJetChart (w : Fin 12 → ℝ) (i : Fin 12) : ℝ :=
  ellipticJetChart (fun j ↦ if hj : j.val < 12 then w ⟨j.val,hj⟩ else 0)
    ⟨i.val,by omega⟩

theorem contDiff_ellipticNonlinearJetChart : ContDiff ℝ 1 ellipticNonlinearJetChart := by
  let fill (w : Fin 12 → ℝ) (j : Fin 14) := if hj : j.val < 12 then w ⟨j.val,hj⟩ else 0
  have hf : ContDiff ℝ 1 fill := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i.val < 12 <;> simp [fill,h] <;> fun_prop
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_pi.mp contDiff_ellipticJetChart) (⟨i.val,by omega⟩ : Fin 14)).comp hf

def ellipticNonlinearWidths (D w₄ w₃ δ w₂ a : ℝ) : Fin 12 → ℝ :=
  ![D,D,D,w₄,w₄,w₃,w₃,δ,δ,w₂,w₂,a]

/-- At fixed center the nonlinear coordinate volume can be estimated before
taking any conditional area in the two free slope variables. -/
theorem elliptic_nonlinear_chart_volume (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ w₄ w₃ δ w₂ a : ℝ, 0 ≤ w₄ → 0 ≤ w₃ → 0 ≤ δ → 0 ≤ w₂ → 0 ≤ a →
      volume (ellipticNonlinearJetChart '' (closedBall 0 D ∩
        rectangularBox (ellipticNonlinearWidths D w₄ w₃ δ w₂ a))) ≤
        ENNReal.ofReal (C * w₄^2 * w₃^2 * δ^2 * w₂^2 * a) := by
  obtain ⟨J,hJ,H⟩ := elliptic_image_le ellipticNonlinearJetChart contDiff_ellipticNonlinearJetChart D
  refine ⟨J*2^12*D^3,by positivity,?_⟩
  intro w₄ w₃ δ w₂ a h₄ h₃ hδ h₂ ha
  let w := ellipticNonlinearWidths D w₄ w₃ δ w₂ a
  have hw (i) : 0 ≤ w i := by fin_cases i <;> simp [w,ellipticNonlinearWidths] <;> positivity
  have hm : volume (rectangularBox w) = ENNReal.ofReal (∏ i, (2 * w i)) := by
    rw [← rectangularBox_volume w hw]
    symm
    apply ofReal_measureReal
    exact (isCompact_Icc.measure_lt_top).ne
  calc
    _ ≤ ENNReal.ofReal J * volume (closedBall 0 D ∩ rectangularBox w) :=
      H _ (measurableSet_closedBall.inter measurableSet_Icc) inter_subset_left
    _ ≤ ENNReal.ofReal J * volume (rectangularBox w) :=
      mul_le_mul_right (measure_mono inter_subset_right) _
    _ = _ := by
      rw [hm,← ENNReal.ofReal_mul hJ.le]
      congr 1
      simp [Fin.prod_univ_succ,w,ellipticNonlinearWidths]
      <;> ring

/-- On a radial bin the harmonic quartic, cubic, quadratic and the radial
quadratic have widths `t`, `tR`, `tR²`, `R²`. -/
theorem elliptic_large_radial_bin_volume (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ t R δ : ℝ, 0 ≤ t → 0 ≤ R → 0 ≤ δ →
      volume (ellipticNonlinearJetChart '' (closedBall 0 D ∩ rectangularBox
        (ellipticNonlinearWidths D t (t*R) δ (t*R^2) (R^2)))) ≤
        ENNReal.ofReal (C * δ^2 * t^6 * R^8) := by
  obtain ⟨C,hC,H⟩ := elliptic_nonlinear_chart_volume D hD
  refine ⟨C,hC,?_⟩
  intro t R δ ht hR hδ
  rw [show C*δ^2*t^6*R^8 = C*t^2*(t*R)^2*δ^2*(t*R^2)^2*R^2 by ring]
  exact H t (t*R) δ (t*R^2) (R^2) ht (by positivity) hδ (by positivity) (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
