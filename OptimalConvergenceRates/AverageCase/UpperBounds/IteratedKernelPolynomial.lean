import OptimalConvergenceRates.AverageCase.UpperBounds.IteratedKernelFilter

/-!
# Polynomial representatives of finite Boolean kernel iteration

Every positive iterate stays in the one-step kernel range, so its ambient polynomial degree is
bounded by `2 * (p * k)` independently of the number of Boolean steps.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- The normalized continuous zonal kernel, regarded as an endomorphism of scalar functions on
the sphere. -/
def normalizedSphereKernelOperator {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) : sphereSet n → ℝ :=
  fun x ↦ normalizedFunctionZonalKernelValue p k base v x.1

/-- Ambient polynomial representative of the order-`m` Boolean iterate. At a successor step the
kernel is applied only to the current residual, so the degree remains the one-step degree. -/
def iteratedKernelPolynomial {n : ℕ} (p k : ℕ) (base : sphereSet n) :
    ℕ → (sphereSet n → ℝ) → MvPolynomial (Fin n) ℝ
  | 0, _ => 0
  | m + 1, v =>
      let P := iteratedKernelPolynomial p k base m v
      P + normalizedFunctionZonalKernelPolynomial p k base
        (fun y ↦ v y - MvPolynomial.eval y.1 P)

@[simp]
theorem iteratedKernelPolynomial_zero {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (v : sphereSet n → ℝ) :
    iteratedKernelPolynomial p k base 0 v = 0 := rfl

@[simp]
theorem iteratedKernelPolynomial_succ {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (m : ℕ) (v : sphereSet n → ℝ) :
    iteratedKernelPolynomial p k base (m + 1) v =
      iteratedKernelPolynomial p k base m v +
        normalizedFunctionZonalKernelPolynomial p k base
          (fun y ↦ v y - MvPolynomial.eval y.1
            (iteratedKernelPolynomial p k base m v)) := rfl

/-- The polynomial range degree does not grow with the number of Boolean steps. -/
theorem iteratedKernelPolynomial_totalDegree_le {n : ℕ} (p k : ℕ)
    (base : sphereSet n) (m : ℕ) (v : sphereSet n → ℝ) :
    (iteratedKernelPolynomial p k base m v).totalDegree ≤ 2 * (p * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [iteratedKernelPolynomial_succ]
      exact (MvPolynomial.totalDegree_add _ _).trans <| max_le ih
        (normalizedFunctionZonalKernelPolynomial_totalDegree_le p k base _)

/-- Coefficientwise integrability of every residual used through step `m`. -/
def IteratedKernelCoeffIntegrable {n : ℕ} (p k : ℕ) (base : sphereSet n) :
    ℕ → (sphereSet n → ℝ) → Prop
  | 0, _ => True
  | m + 1, v =>
      IteratedKernelCoeffIntegrable p k base m v ∧
        ZonalKernelCoeffIntegrable p k
          (fun y ↦ v y - MvPolynomial.eval y.1
            (iteratedKernelPolynomial p k base m v))

/-- Evaluation of one successor polynomial step is the previous approximation plus the kernel
applied to its residual. -/
theorem eval_iteratedKernelPolynomial_succ {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (m : ℕ) (v : sphereSet n → ℝ)
    (hres : ZonalKernelCoeffIntegrable p k
      (fun y ↦ v y - MvPolynomial.eval y.1
        (iteratedKernelPolynomial p k base m v)))
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (iteratedKernelPolynomial p k base (m + 1) v) =
      MvPolynomial.eval x (iteratedKernelPolynomial p k base m v) +
        normalizedFunctionZonalKernelValue p k base
          (fun y ↦ v y - MvPolynomial.eval y.1
            (iteratedKernelPolynomial p k base m v)) x := by
  rw [iteratedKernelPolynomial_succ, map_add,
    eval_normalizedFunctionZonalKernelPolynomial p k base _ hres x]

/-- Under the explicit coefficient-integrability hypotheses, the polynomial representative
evaluates on the sphere to the abstract Boolean iterate. -/
theorem eval_iteratedKernelPolynomial {n : ℕ} (p k : ℕ) (base : sphereSet n)
    (m : ℕ) (v : sphereSet n → ℝ) (hcoeff : IteratedKernelCoeffIntegrable p k base m v)
    (x : sphereSet n) :
    MvPolynomial.eval x.1 (iteratedKernelPolynomial p k base m v) =
      booleanIterate (normalizedSphereKernelOperator p k base) m v x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      have hprev : IteratedKernelCoeffIntegrable p k base m v := hcoeff.1
      have hres := hcoeff.2
      rw [eval_iteratedKernelPolynomial_succ p k base m v hres x.1,
        booleanIterate_succ, ih hprev]
      congr 1
      unfold normalizedSphereKernelOperator
      congr 1
      funext y
      rw [ih hprev y]
      rfl

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
