import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationWordCommutation

/-!
# Comparing rotation words with ambient derivative jets

This module proves a uniform, finite-order comparison between ordered arbitrary-plane rotation
words and ordinary Fréchet derivatives in the ambient product norm.
-/

open Finset MvPolynomial Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem sphereRotationPlaneCLM_norm_le {n : ℕ} (plane : SphereRotationPlane n) :
    ‖sphereRotationPlaneCLM plane‖ ≤ 2 * (n : ℝ) := by
  apply (sphereRotationPlaneCLM plane).opNorm_le_bound (by positivity)
  intro z
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg z))]
  intro i
  have haxisDot : |dot plane.axis.1 z| ≤ (n : ℝ) * ‖z‖ := by
    calc
      |dot plane.axis.1 z| ≤ ∑ j, |plane.axis.1 j * z j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _hj
        rw [abs_mul]
        have ha := abs_coord_le_one_of_mem_sphere plane.axis.2 j
        have hz : |z j| ≤ ‖z‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
        nlinarith [abs_nonneg (z j)]
      _ = (n : ℝ) * ‖z‖ := by simp
  have htangentDot : |dot plane.tangent.1 z| ≤ (n : ℝ) * ‖z‖ := by
    calc
      |dot plane.tangent.1 z| ≤ ∑ j, |plane.tangent.1 j * z j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ‖z‖ := by
        apply Finset.sum_le_sum
        intro j _hj
        rw [abs_mul]
        have ha := abs_coord_le_one_of_mem_sphere plane.tangent.2 j
        have hz : |z j| ≤ ‖z‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
        nlinarith [abs_nonneg (z j)]
      _ = (n : ℝ) * ‖z‖ := by simp
  change ‖sphereRotationPlaneVector plane z i‖ ≤ 2 * (n : ℝ) * ‖z‖
  simp only [sphereRotationPlaneVector, Real.norm_eq_abs]
  calc
    |dot plane.axis.1 z * plane.tangent.1 i -
        dot plane.tangent.1 z * plane.axis.1 i| ≤
        |dot plane.axis.1 z| * |plane.tangent.1 i| +
          |dot plane.tangent.1 z| * |plane.axis.1 i| := by
      simpa only [abs_mul] using
        abs_sub (dot plane.axis.1 z * plane.tangent.1 i)
          (dot plane.tangent.1 z * plane.axis.1 i)
    _ ≤ ((n : ℝ) * ‖z‖) * 1 + ((n : ℝ) * ‖z‖) * 1 := by
      gcongr
      · exact abs_coord_le_one_of_mem_sphere plane.tangent.2 i
      · exact abs_coord_le_one_of_mem_sphere plane.axis.2 i
    _ = 2 * (n : ℝ) * ‖z‖ := by ring

theorem norm_iteratedFDeriv_sphereRotationPlaneVector_le {n q : ℕ}
    (plane : SphereRotationPlane n) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) :
    ‖iteratedFDeriv ℝ q (sphereRotationPlaneVector plane) x‖ ≤
      2 * (n : ℝ) + 1 := by
  let L := sphereRotationPlaneCLM plane
  have hL : ‖L‖ ≤ 2 * (n : ℝ) := sphereRotationPlaneCLM_norm_le plane
  cases q with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖L x‖ ≤ _
      calc
        ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
        _ ≤ (2 * (n : ℝ)) * 1 :=
          mul_le_mul hL hx (norm_nonneg x) (by positivity)
        _ ≤ 2 * (n : ℝ) + 1 := by linarith
  | succ q =>
      cases q with
      | zero =>
          rw [norm_iteratedFDeriv_one]
          change ‖fderiv ℝ (fun y ↦ L y) x‖ ≤ _
          rw [L.fderiv]
          linarith
      | succ q =>
          change ‖iteratedFDeriv ℝ (q + 2) (fun y ↦ L y) x‖ ≤ _
          rw [← norm_iteratedFDeriv_fderiv (n := q + 1)]
          have hfderiv : fderiv ℝ (fun y ↦ L y) = fun _ ↦ L := by
            funext y
            exact L.fderiv
          rw [hfderiv, iteratedFDeriv_const_of_ne (by omega : q + 1 ≠ 0)]
          simp only [Pi.zero_apply, norm_zero]
          positivity

def ambientJetNorm {n : ℕ} (q : ℕ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), ‖iteratedFDeriv ℝ j f x‖

theorem ambientJetNorm_nonneg {n q : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : 0 ≤ ambientJetNorm q f x := by
  unfold ambientJetNorm
  positivity

theorem norm_iteratedFDeriv_le_ambientJetNorm {n q j : ℕ}
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (hj : j ≤ q) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ambientJetNorm q f x := by
  unfold ambientJetNorm
  refine Finset.single_le_sum (s := Finset.range (q + 1))
    (f := fun i ↦ ‖iteratedFDeriv ℝ i f x‖) ?_ ?_
  · intro i _hi
    positivity
  · simp only [Finset.mem_range]
    omega

def sphereRotationAmbientBase (n q : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) * 2 ^ q

theorem sphereRotationAmbientBase_nonneg (n q : ℕ) :
    0 ≤ sphereRotationAmbientBase n q := by
  unfold sphereRotationAmbientBase
  positivity

theorem rotationWord_le_ambientJet_aux {n Q j : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ Q f) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1)
    (horder : j + word.length ≤ Q) :
    ‖iteratedFDeriv ℝ j (spherePlaneRotationWordValue word f) x‖ ≤
      sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x := by
  induction word generalizing j with
  | nil =>
      simp only [spherePlaneRotationWordValue, List.length_nil, pow_zero, one_mul]
      exact norm_iteratedFDeriv_le_ambientJetNorm f x (by simpa using horder)
  | cons plane word ih =>
      have hjQ : j ≤ Q := by
        simp only [List.length_cons] at horder
        omega
      have htail : ContDiff ℝ (j + 1)
          (spherePlaneRotationWordValue word f) := by
        apply contDiff_spherePlaneRotationWordValue word
        have hneeded : (j + 1) + word.length ≤ Q := by
          simp only [List.length_cons] at horder
          omega
        exact hf.of_le (by exact_mod_cast hneeded)
      have hfderiv : ContDiff ℝ j
          (fun y ↦ fderiv ℝ (spherePlaneRotationWordValue word f) y) :=
        htail.fderiv_right (m := j) (by exact_mod_cast Nat.lt_succ_self j)
      have hvector : ContDiff ℝ j (sphereRotationPlaneVector plane) := by
        simpa only [← sphereRotationPlaneCLM_apply] using!
          (sphereRotationPlaneCLM plane).contDiff
      have hproduct := norm_iteratedFDeriv_clm_apply hfderiv hvector x
        le_rfl
      change ‖iteratedFDeriv ℝ j
          (spherePlaneRotationValue (spherePlaneRotationWordValue word f) plane) x‖ ≤ _
      change ‖iteratedFDeriv ℝ j
          (fun y ↦ (fderiv ℝ (spherePlaneRotationWordValue word f) y)
            (sphereRotationPlaneVector plane y)) x‖ ≤ _
      calc
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i
                (fderiv ℝ (spherePlaneRotationWordValue word f)) x‖ *
              ‖iteratedFDeriv ℝ (j - i) (sphereRotationPlaneVector plane) x‖ :=
            hproduct
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              (sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x) *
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
                  (fderiv ℝ (spherePlaneRotationWordValue word f)) x‖ ≤
                  sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x := by
              rw [norm_iteratedFDeriv_fderiv]
              exact htailBound
            have hfieldBound :=
              norm_iteratedFDeriv_sphereRotationPlaneVector_le plane x hx
                (q := j - i)
            gcongr
            exact mul_nonneg (by positivity)
              (mul_nonneg (pow_nonneg (sphereRotationAmbientBase_nonneg n Q) _)
                (ambientJetNorm_nonneg f x))
        _ = (2 : ℝ) ^ j *
              (sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x *
                (2 * (n : ℝ) + 1)) := by
            simp_rw [mul_assoc]
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose j
        _ ≤ (2 : ℝ) ^ Q *
              (sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x *
                (2 * (n : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjQ)
              (mul_nonneg
                (mul_nonneg (pow_nonneg (sphereRotationAmbientBase_nonneg n Q) _)
                  (ambientJetNorm_nonneg f x)) (by positivity))
        _ = sphereRotationAmbientBase n Q ^ (plane :: word).length *
              ambientJetNorm Q f x := by
            simp only [sphereRotationAmbientBase, List.length_cons, pow_succ]
            ring

theorem rotationWord_le_ambientJet {n Q : ℕ}
    (word : List (SphereRotationPlane n)) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ Q f) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1)
    (hword : word.length ≤ Q) :
    |spherePlaneRotationWordValue word f x| ≤
      sphereRotationAmbientBase n Q ^ word.length * ambientJetNorm Q f x := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    rotationWord_le_ambientJet_aux word hf x hx (j := 0) (by simpa using hword)

end UpperBounds
end AverageCase
end OptimalConvergenceRates
