import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedChartProfile

/-! Free slope coordinates in a signed chart. A further spatial dilation by
`L` and objective normalization by `L⁻⁴` multiply the inverse area
Jacobian by `L⁶`. The bound applies to translated, arbitrary slope windows. -/

noncomputable section
open Set MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def signedSlopeMatrix (δ A r j L e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let k := 2/(δ*A*r^3*j*L^3)
  !![k*j, 0; k*e, k]

theorem signedSlopeMatrix_det {δ A r j L : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hr : 0 < r)
    (hj : 0 < j) (hL : 0 < L) (e : ℝ) :
    (signedSlopeMatrix δ A r j L e).det = 4/(δ^2*A^2*r^6*j*L^6) := by
  simp [signedSlopeMatrix, Matrix.det_fin_two]
  field_simp
  <;> ring

def slopeCoefficients (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ fderiv ℝ f x (Pi.single i 1)

def slopeFunctional (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

theorem slopeFunctional_apply (v x : Fin 2 → ℝ) : slopeFunctional v x = ∑ i, v i*x i := by
  simp [slopeFunctional, smul_eq_mul]

theorem slopeCoefficients_affine {f g : (Fin 2 → ℝ) → ℝ} {x v : Fin 2 → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (he : g =ᶠ[nhds x] fun y ↦ f y + (slopeFunctional v y+c)) :
    slopeCoefficients g x = slopeCoefficients f x + v := by
  have H := (hf.hasFDerivAt.add ((slopeFunctional v).hasFDerivAt.add_const c)).congr_of_eventuallyEq he
  ext i
  simp [slopeCoefficients,H.fderiv,slopeFunctional_apply,Pi.single_apply]

def microProfile (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (L : ℝ) (y : Fin 2 → ℝ) :=
  (L^4)⁻¹*f (x+L • y)

theorem slopeCoefficients_microProfile {f : (Fin 2 → ℝ) → ℝ} (x y : Fin 2 → ℝ) {L : ℝ}
    (hL : 0 < L) (hf : DifferentiableAt ℝ f (x+L • y)) :
    slopeCoefficients (microProfile f x L) y = (L^3)⁻¹ • slopeCoefficients f (x+L • y) := by
  let T := L • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
  have ht : HasFDerivAt (fun z ↦ x+L • z) T y := T.hasFDerivAt.const_add x
  have hh := ((hf.hasFDerivAt.comp y ht).const_mul (L^4)⁻¹).fderiv
  ext i
  change fderiv ℝ (fun z ↦ (L^4)⁻¹*f (x+L • z)) y (Pi.single i 1) = _
  simp only [Function.comp_apply] at hh
  rw [hh]
  simp [slopeCoefficients,T,smul_eq_mul]
  field_simp
  <;> ring

theorem signedSlopeMatrix_micro (δ A r j L e : ℝ) (u : Fin 2 → ℝ) :
    (signedSlopeMatrix δ A r j L e).mulVec u =
      (L^3)⁻¹ • (signedSlopeMatrix δ A r j 1 e).mulVec u := by
  ext i
  fin_cases i <;> simp [signedSlopeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev] <;> ring

theorem micro_slope_difference {f g : (Fin 2 → ℝ) → ℝ} (x y : Fin 2 → ℝ) {L : ℝ}
    (hL : 0 < L) (δ A r j e : ℝ) (u : Fin 2 → ℝ) {K : ℝ}
    (hf : DifferentiableAt ℝ f (x+L • y))
    (he : g =ᶠ[nhds (x+L • y)] fun z ↦ f z+
      (slopeFunctional ((signedSlopeMatrix δ A r j 1 e).mulVec u) z+K)) :
    slopeCoefficients (microProfile g x L) y =
      slopeCoefficients (microProfile f x L) y + (signedSlopeMatrix δ A r j L e).mulVec u := by
  have hg := (hf.add (((slopeFunctional _).differentiableAt).add_const K)).congr_of_eventuallyEq he
  rw [slopeCoefficients_microProfile x y hL hg, slopeCoefficients_microProfile x y hL hf,
    slopeCoefficients_affine hf he, smul_add, signedSlopeMatrix_micro δ A r j L e u]

theorem signed_slope_window_volume {δ A r j L : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hr : 0 < r)
    (hj : 0 < j) (hL : 0 < L) (e : ℝ) (b : Fin 2 → ℝ) (W : Set (Fin 2 → ℝ)) :
    volume ((fun u : TiltPlane ↦ b + (signedSlopeMatrix δ A r j L e).mulVec (WithLp.ofLp u)) ⁻¹' W) =
      ENNReal.ofReal (δ^2*A^2*r^6*j*L^6/4) * volume W := by
  let T := (signedSlopeMatrix δ A r j L e).toLin'
  let B := (fun z : Fin 2 → ℝ ↦ b+z) ⁻¹' W
  let E := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hE : MeasurePreserving E volume volume := PiLp.volume_preserving_toLp (Fin 2)
  change volume (E.symm ⁻¹' (T ⁻¹' B)) = _
  rw [(hE.symm E).measure_preimage_equiv, Measure.addHaar_preimage_linearMap volume
    (show LinearMap.det T ≠ 0 by rw [LinearMap.det_toLin', signedSlopeMatrix_det hδ hA hr hj hL]; positivity),
    LinearMap.det_toLin', signedSlopeMatrix_det hδ hA hr hj hL, abs_of_nonneg (by positivity)]
  dsimp only [B]
  rw [measure_preimage_add]
  congr 2
  field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
