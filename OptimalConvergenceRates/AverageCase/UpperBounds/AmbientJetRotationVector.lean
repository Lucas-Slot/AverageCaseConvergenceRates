import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetRotation
import OptimalConvergenceRates.QuarticConvergence.PutinarCube.PositiveKernelContraction

/-!
# Vector-valued ambient-jet comparison

The scalar ambient comparison is lifted to arbitrary normed target spaces, in particular the
Euclidean space containing a finite family of patch factors.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

section VectorValued

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of a vector-valued ambient function along an arbitrary sphere-plane rotation. -/
def spherePlaneRotationVectorValue {n : ℕ} (f : (Fin n → ℝ) → V)
    (plane : SphereRotationPlane n) (x : Fin n → ℝ) : V :=
  fderiv ℝ f x (sphereRotationPlaneVector plane x)

/-- Ordered rotation derivatives for vector-valued ambient functions. -/
def spherePlaneRotationWordVectorValue {n : ℕ} :
    List (SphereRotationPlane n) → ((Fin n → ℝ) → V) → ((Fin n → ℝ) → V)
  | [], f => f
  | plane :: word, f =>
      spherePlaneRotationVectorValue (spherePlaneRotationWordVectorValue word f) plane

/-- A vector-valued rotation word consumes one derivative per letter. -/
theorem contDiff_spherePlaneRotationWordVectorValue {n q : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → V}
    (hf : ContDiff ℝ (q + word.length) f) :
    ContDiff ℝ q (spherePlaneRotationWordVectorValue word f) := by
  induction word generalizing q f with
  | nil => simpa [spherePlaneRotationWordVectorValue] using hf
  | cons plane word ih =>
      unfold spherePlaneRotationWordVectorValue spherePlaneRotationVectorValue
      have htail : ContDiff ℝ (q + 1)
          (spherePlaneRotationWordVectorValue word f) := by
        apply ih
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one,
          add_assoc, add_comm, add_left_comm] using hf
      have hv : ContDiff ℝ q (sphereRotationPlaneVector plane) := by
        simpa only [← sphereRotationPlaneCLM_apply] using!
          (sphereRotationPlaneCLM plane).contDiff
      exact (htail.fderiv_right (m := q)
        (by exact_mod_cast Nat.lt_succ_self q)).clm_apply hv

/-- Sum of the ordinary ambient derivative norms through order `q`. -/
def ambientVectorJetNorm {n : ℕ} (q : ℕ) (f : (Fin n → ℝ) → V)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), ‖iteratedFDeriv ℝ j f x‖

theorem ambientVectorJetNorm_nonneg {n q : ℕ} (f : (Fin n → ℝ) → V)
    (x : Fin n → ℝ) : 0 ≤ ambientVectorJetNorm q f x := by
  unfold ambientVectorJetNorm
  positivity

theorem norm_iteratedFDeriv_le_ambientVectorJetNorm {n q j : ℕ}
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) (hj : j ≤ q) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ambientVectorJetNorm q f x := by
  unfold ambientVectorJetNorm
  refine Finset.single_le_sum (s := Finset.range (q + 1))
    (f := fun i ↦ ‖iteratedFDeriv ℝ i f x‖) ?_ ?_
  · intro i _hi
    positivity
  · simp only [Finset.mem_range]
    omega

/-- Vector-valued version of the ambient-jet comparison. -/
theorem rotationWordVector_le_ambientJet_aux {n Q j : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → V}
    (hf : ContDiff ℝ Q f) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1)
    (horder : j + word.length ≤ Q) :
    ‖iteratedFDeriv ℝ j (spherePlaneRotationWordVectorValue word f) x‖ ≤
      sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x := by
  induction word generalizing j with
  | nil =>
      simp only [spherePlaneRotationWordVectorValue, List.length_nil, pow_zero, one_mul]
      exact norm_iteratedFDeriv_le_ambientVectorJetNorm f x (by simpa using horder)
  | cons plane word ih =>
      have hjQ : j ≤ Q := by
        simp only [List.length_cons] at horder
        omega
      have htail : ContDiff ℝ (j + 1)
          (spherePlaneRotationWordVectorValue word f) := by
        apply contDiff_spherePlaneRotationWordVectorValue word
        have hneeded : (j + 1) + word.length ≤ Q := by
          simp only [List.length_cons] at horder
          omega
        exact hf.of_le (by exact_mod_cast hneeded)
      have hfderiv : ContDiff ℝ j
          (fun y ↦ fderiv ℝ (spherePlaneRotationWordVectorValue word f) y) :=
        htail.fderiv_right (m := j) (by exact_mod_cast Nat.lt_succ_self j)
      have hvector : ContDiff ℝ j (sphereRotationPlaneVector plane) := by
        simpa only [← sphereRotationPlaneCLM_apply] using!
          (sphereRotationPlaneCLM plane).contDiff
      have hproduct := norm_iteratedFDeriv_clm_apply hfderiv hvector x le_rfl
      change ‖iteratedFDeriv ℝ j
          (spherePlaneRotationVectorValue
            (spherePlaneRotationWordVectorValue word f) plane) x‖ ≤ _
      change ‖iteratedFDeriv ℝ j
          (fun y ↦ (fderiv ℝ (spherePlaneRotationWordVectorValue word f) y)
            (sphereRotationPlaneVector plane y)) x‖ ≤ _
      calc
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i
                (fderiv ℝ (spherePlaneRotationWordVectorValue word f)) x‖ *
              ‖iteratedFDeriv ℝ (j - i) (sphereRotationPlaneVector plane) x‖ :=
            hproduct
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              (sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x) *
              (2 * (n : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro i hi
            have hij : i ≤ j := by
              simp only [Finset.mem_range] at hi
              omega
            have hiorder : i + 1 + word.length ≤ Q := by
              simp only [List.length_cons] at horder
              omega
            have htailBound := ih (j := i + 1) hiorder
            have htailFderivBound :
                ‖iteratedFDeriv ℝ i
                  (fderiv ℝ (spherePlaneRotationWordVectorValue word f)) x‖ ≤
                  sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x := by
              rw [norm_iteratedFDeriv_fderiv]
              exact htailBound
            have hfieldBound :=
              norm_iteratedFDeriv_sphereRotationPlaneVector_le plane x hx
                (q := j - i)
            gcongr
            exact mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (sphereRotationAmbientBase_nonneg n Q) _)
                (ambientVectorJetNorm_nonneg f x))
        _ = (2 : ℝ) ^ j *
              (sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x *
                (2 * (n : ℝ) + 1)) := by
            simp_rw [mul_assoc]
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ (2 : ℝ) ^ Q *
              (sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x *
                (2 * (n : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjQ)
              (mul_nonneg
                (mul_nonneg (pow_nonneg (sphereRotationAmbientBase_nonneg n Q) _)
                  (ambientVectorJetNorm_nonneg f x)) (by positivity))
        _ = sphereRotationAmbientBase n Q ^ (plane :: word).length *
              ambientVectorJetNorm Q f x := by
            simp only [sphereRotationAmbientBase, List.length_cons, pow_succ]
            ring

/-- A vector rotation word at a product-unit point is controlled by the ordinary ambient jet. -/
theorem rotationWordVector_le_ambientJet {n Q : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → V}
    (hf : ContDiff ℝ Q f) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1)
    (hword : word.length ≤ Q) :
    ‖spherePlaneRotationWordVectorValue word f x‖ ≤
      sphereRotationAmbientBase n Q ^ word.length * ambientVectorJetNorm Q f x := by
  simpa only [norm_iteratedFDeriv_zero] using
    rotationWordVector_le_ambientJet_aux word hf x hx (j := 0) (by simpa using hword)

end VectorValued

end UpperBounds
end AverageCase
end OptimalConvergenceRates
