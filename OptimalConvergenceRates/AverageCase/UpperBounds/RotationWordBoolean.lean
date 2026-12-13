import OptimalConvergenceRates.AverageCase.UpperBounds.RotationWords
import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelPolynomial

/-!
# Ordered rotations of Boolean kernel iterates

This module proves that the polynomial representative of every finite Boolean iterate commutes
with every ordered coordinate-rotation word. The proof keeps a smooth ambient residual at each
step, so the differentiability consumed by a word is explicit.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- Ordered rotation words preserve subtraction when both ambient functions have the required
finite differentiability. -/
theorem rotationWordValue_sub {n : ℕ}
    (word : List (CoordinateRotationPlane n))
    {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ word.length f) (hg : ContDiff ℝ word.length g)
    (x : Fin n → ℝ) :
    rotationWordValue word (fun y ↦ f y - g y) x =
      rotationWordValue word f x - rotationWordValue word g x := by
  induction word generalizing f g x with
  | nil => rfl
  | cons a word ih =>
      have hfOne : ContDiff ℝ 1 (rotationWordValue word f) := by
        apply contDiff_rotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one,
          add_comm] using hf
      have hgOne : ContDiff ℝ 1 (rotationWordValue word g) := by
        apply contDiff_rotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one,
          add_comm] using hg
      have htail : rotationWordValue word (fun y ↦ f y - g y) =
          fun y ↦ rotationWordValue word f y - rotationWordValue word g y := by
        funext y
        exact ih (hf.of_le (by simp)) (hg.of_le (by simp)) y
      simp only [rotationWordValue]
      rw [htail]
      unfold coordinateRotationValue
      have hfd : DifferentiableAt ℝ (rotationWordValue word f) x :=
        (hfOne.differentiable (by norm_num)).differentiableAt
      have hgd : DifferentiableAt ℝ (rotationWordValue word g) x :=
        (hgOne.differentiable (by norm_num)).differentiableAt
      change (fderiv ℝ (rotationWordValue word f -
          rotationWordValue word g) x)
          (coordinateRotationVector a.first a.second x) = _
      rw [fderiv_sub hfd hgd]
      rfl

@[simp]
theorem rotationWordDeriv_zero {n : ℕ}
    (word : List (CoordinateRotationPlane n)) :
    rotationWordDeriv word (0 : MvPolynomial (Fin n) ℝ) = 0 := by
  induction word with
  | nil => rfl
  | cons a word ih => simp [rotationWordDeriv, ih]

@[simp]
theorem rotationWordDeriv_add {n : ℕ}
    (word : List (CoordinateRotationPlane n))
    (P Q : MvPolynomial (Fin n) ℝ) :
    rotationWordDeriv word (P + Q) =
      rotationWordDeriv word P + rotationWordDeriv word Q := by
  induction word with
  | nil => rfl
  | cons a word ih => simp [rotationWordDeriv, ih]

/-- A finite Boolean kernel approximant commutes exactly with every ordered rotation word.
The right-hand side is the Boolean iterate applied to the corresponding derivative of the
original ambient source. -/
theorem eval_rotationWordDeriv_iteratedKernelPolynomial
    {n : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (m : ℕ) (word : List (CoordinateRotationPlane n))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ word.length f)
    (x : sphereSet n) :
    MvPolynomial.eval x.1
        (rotationWordDeriv word
          (iteratedKernelPolynomial p k base m (fun y ↦ f y.1))) =
      booleanIterate (normalizedSphereKernelOperator p k base) m
        (fun y ↦ rotationWordValue word f y.1) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      let P := iteratedKernelPolynomial p k base m (fun y ↦ f y.1)
      let r : (Fin n → ℝ) → ℝ := fun z ↦ f z - MvPolynomial.eval z P
      have hP : ContDiff ℝ word.length (fun z ↦ MvPolynomial.eval z P) :=
        mvPolynomial_eval_contDiff P word.length
      have hr : ContDiff ℝ word.length r := hf.sub hP
      calc
        MvPolynomial.eval x.1
            (rotationWordDeriv word
              (iteratedKernelPolynomial p k base (m + 1) (fun y ↦ f y.1))) =
            MvPolynomial.eval x.1 (rotationWordDeriv word P) +
              MvPolynomial.eval x.1
                (rotationWordDeriv word
                  (normalizedFunctionZonalKernelPolynomial p k base
                    (fun y ↦ r y.1))) := by
          simp only [iteratedKernelPolynomial_succ, P, r,
            rotationWordDeriv_add, map_add]
        _ = booleanIterate (normalizedSphereKernelOperator p k base) m
              (fun y ↦ rotationWordValue word f y.1) x +
            normalizedFunctionZonalKernelValue p k base
              (fun y ↦ rotationWordValue word r y.1) x.1 := by
          rw [ih]
          congr 1
          exact eval_rotationWordDeriv_normalizedFunctionZonalKernelPolynomial
            hn p k base word hr x
        _ = booleanIterate (normalizedSphereKernelOperator p k base) m
              (fun y ↦ rotationWordValue word f y.1) x +
            normalizedSphereKernelOperator p k base
              ((fun y ↦ rotationWordValue word f y.1) -
                booleanIterate (normalizedSphereKernelOperator p k base) m
                  (fun y ↦ rotationWordValue word f y.1)) x := by
          congr 1
          change normalizedFunctionZonalKernelValue p k base
              (fun y ↦ rotationWordValue word r y.1) x.1 =
            normalizedFunctionZonalKernelValue p k base
              ((fun y ↦ rotationWordValue word f y.1) -
                booleanIterate (normalizedSphereKernelOperator p k base) m
                  (fun y ↦ rotationWordValue word f y.1)) x.1
          apply congrArg (fun v ↦ normalizedFunctionZonalKernelValue p k base v x.1)
          funext y
          change rotationWordValue word r y.1 = _
          rw [show r = fun z ↦ f z - MvPolynomial.eval z P by rfl,
            rotationWordValue_sub word hf hP]
          change rotationWordValue word f y.1 -
              rotationWordValue word (fun z ↦ MvPolynomial.eval z P) y.1 =
            rotationWordValue word f y.1 -
              booleanIterate (normalizedSphereKernelOperator p k base) m
                (fun z ↦ rotationWordValue word f z.1) y
          rw [rotationWordValue_mvPolynomial_eval, ih y]
        _ = booleanIterate (normalizedSphereKernelOperator p k base) (m + 1)
              (fun y ↦ rotationWordValue word f y.1) x := rfl

/-- The smooth ambient residual after `m` Boolean steps has ordered rotations equal to the
abstract order-`m` Boolean residual of the corresponding rotations of the source. -/
theorem rotationWordValue_booleanResidualAmbient
    {n : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (m : ℕ) (word : List (CoordinateRotationPlane n))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ word.length f)
    (x : sphereSet n) :
    rotationWordValue word
        (fun z ↦ f z - MvPolynomial.eval z
          (iteratedKernelPolynomial p k base m (fun y ↦ f y.1))) x.1 =
      (fun y ↦ rotationWordValue word f y.1) x -
        booleanIterate (normalizedSphereKernelOperator p k base) m
          (fun y ↦ rotationWordValue word f y.1) x := by
  let P := iteratedKernelPolynomial p k base m (fun y ↦ f y.1)
  have hP : ContDiff ℝ word.length (fun z ↦ MvPolynomial.eval z P) :=
    mvPolynomial_eval_contDiff P word.length
  rw [rotationWordValue_sub word hf hP]
  rw [rotationWordValue_mvPolynomial_eval]
  exact congrArg (fun z ↦ rotationWordValue word f x.1 - z)
    (eval_rotationWordDeriv_iteratedKernelPolynomial
      hn p k base m word hf x)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
