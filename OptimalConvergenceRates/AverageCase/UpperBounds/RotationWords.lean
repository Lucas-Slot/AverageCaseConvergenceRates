import OptimalConvergenceRates.QuarticConvergence.PutinarCube.FilteredRootHessianCommutation

/-!
# Ordered coordinate-rotation words

The exponent-five filter uses ordered words of infinitesimal coordinate rotations. This module
records the order in the type of a word, proves the exact loss of one derivative per letter,
and upgrades the existing one-rotation kernel commutation theorem to arbitrary finite words.
No two letters are interchanged: coordinate-rotation vector fields need not commute.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- An oriented coordinate two-plane. Requiring distinct coordinates removes the trivial
generator and supplies exactly the hypothesis needed by `coordinateRotationFlow`. -/
structure CoordinateRotationPlane (n : ℕ) where
  first : Fin n
  second : Fin n
  ne : first ≠ second

/-- The ordered rotation derivative associated with a word. The head letter acts last on the
function represented by the tail, matching `X_(a :: w) = X_a (X_w)`. -/
def rotationWordValue {n : ℕ} :
    List (CoordinateRotationPlane n) → ((Fin n → ℝ) → ℝ) →
      ((Fin n → ℝ) → ℝ)
  | [], f => f
  | a :: word, f => coordinateRotationValue (rotationWordValue word f)
      a.first a.second

/-- Algebraic counterpart of `rotationWordValue` on multivariate polynomials. -/
def rotationWordDeriv {n : ℕ} :
    List (CoordinateRotationPlane n) → MvPolynomial (Fin n) ℝ →
      MvPolynomial (Fin n) ℝ
  | [], P => P
  | a :: word, P => rotationDeriv a.first a.second (rotationWordDeriv word P)

/-- One coordinate-rotation derivative consumes exactly one order of differentiability. -/
theorem contDiff_coordinateRotationValue_nat {n q : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ (q + 1) f)
    (a : CoordinateRotationPlane n) :
    ContDiff ℝ q (coordinateRotationValue f a.first a.second) := by
  unfold coordinateRotationValue
  have hv : ContDiff ℝ q
      (fun y ↦ coordinateRotationVector a.first a.second y) := by
    simpa only [← coordinateRotationCLM_apply] using!
      (coordinateRotationCLM a.first a.second).contDiff
  exact (hf.fderiv_right (m := q) (by exact_mod_cast Nat.lt_succ_self q)).clm_apply hv

/-- A word of length `r` consumes exactly `r` derivatives. -/
theorem contDiff_rotationWordValue {n q : ℕ}
    (word : List (CoordinateRotationPlane n))
    {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (q + word.length) f) :
    ContDiff ℝ q (rotationWordValue word f) := by
  induction word generalizing q f with
  | nil => simpa [rotationWordValue] using hf
  | cons a word ih =>
      apply contDiff_coordinateRotationValue_nat
      apply ih
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hf

/-- Evaluation of the normalized-kernel polynomial for a differentiable source. This adapter
discharges coefficient integrability from compactness and continuity. -/
theorem eval_normalizedFunctionZonalKernelPolynomial_of_contDiff
    {n : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 0 f)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x
        (normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)) =
      normalizedFunctionZonalKernelValue p k base (fun y ↦ f y.1) x := by
  have hv : Continuous (fun y : sphereSet n ↦ f y.1) :=
    hf.continuous.comp continuous_subtype_val
  have hcoeff : ZonalKernelCoeffIntegrable p k (fun y : sphereSet n ↦ f y.1) :=
    zonalKernelCoeffIntegrable_of_continuous (by omega) p k _ hv
      (zonalKernelCoeffContinuous p k)
  exact eval_normalizedFunctionZonalKernelPolynomial p k base
    (fun y ↦ f y.1) hcoeff x

/-- Exact commutation of the normalized zonal kernel with every ordered rotation word. -/
theorem eval_rotationWordDeriv_normalizedFunctionZonalKernelPolynomial
    {n : ℕ} (hn : 2 ≤ n) (p k : ℕ) (base : sphereSet n)
    (word : List (CoordinateRotationPlane n))
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ word.length f)
    (x : sphereSet n) :
    MvPolynomial.eval x.1
        (rotationWordDeriv word
          (normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1))) =
      normalizedFunctionZonalKernelValue p k base
        (fun y ↦ rotationWordValue word f y.1) x.1 := by
  induction word generalizing f x with
  | nil =>
      simpa [rotationWordDeriv, rotationWordValue] using
        eval_normalizedFunctionZonalKernelPolynomial_of_contDiff
          hn p k base hf x.1
  | cons a word ih =>
      let g : (Fin n → ℝ) → ℝ := rotationWordValue word f
      let P := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ f y.1)
      let Q := normalizedFunctionZonalKernelPolynomial p k base (fun y ↦ g y.1)
      have hfTail : ContDiff ℝ word.length f :=
        hf.of_le (by simp)
      have hg : ContDiff ℝ 1 g := by
        dsimp [g]
        apply contDiff_rotationWordValue word
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hf
      have hsphere : ∀ z : sphereSet n,
          MvPolynomial.eval z.1 (rotationWordDeriv word P) =
            MvPolynomial.eval z.1 Q := by
        intro z
        calc
          MvPolynomial.eval z.1 (rotationWordDeriv word P) =
              normalizedFunctionZonalKernelValue p k base
                (fun y ↦ rotationWordValue word f y.1) z.1 := by
            exact ih hfTail z
          _ = normalizedFunctionZonalKernelValue p k base
                (fun y ↦ g y.1) z.1 := rfl
          _ = MvPolynomial.eval z.1 Q := by
            symm
            exact eval_normalizedFunctionZonalKernelPolynomial_of_contDiff
              hn p k base (hg.of_le (by norm_num)) z.1
      calc
        MvPolynomial.eval x.1 (rotationWordDeriv (a :: word) P) =
            MvPolynomial.eval x.1 (rotationDeriv a.first a.second Q) := by
          rw [rotationWordDeriv]
          exact eval_rotationDeriv_eq_of_eq_on_sphere
            (rotationWordDeriv word P) Q hsphere a.first a.second a.ne x
        _ = normalizedFunctionZonalKernelValue p k base
              (fun y ↦ coordinateRotationValue g a.first a.second y.1) x.1 :=
          eval_rotationDeriv_normalizedFunctionZonalKernelPolynomial
            hn p k base hg a.first a.second a.ne x
        _ = normalizedFunctionZonalKernelValue p k base
              (fun y ↦ rotationWordValue (a :: word) f y.1) x.1 := rfl

/-- Rotation words of polynomial evaluations are represented by the corresponding iterated
algebraic derivations. -/
theorem rotationWordValue_mvPolynomial_eval {n : ℕ}
    (word : List (CoordinateRotationPlane n)) (P : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    rotationWordValue word (fun y ↦ MvPolynomial.eval y P) x =
      MvPolynomial.eval x (rotationWordDeriv word P) := by
  induction word generalizing x with
  | nil => rfl
  | cons a word ih =>
      rw [rotationWordValue, rotationWordDeriv]
      have hfun : rotationWordValue word (fun y ↦ MvPolynomial.eval y P) =
          fun y ↦ MvPolynomial.eval y (rotationWordDeriv word P) := by
        funext y
        exact ih y
      rw [hfun]
      exact coordinateRotationValue_mvPolynomial_eval
        (rotationWordDeriv word P) a.first a.second x

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
