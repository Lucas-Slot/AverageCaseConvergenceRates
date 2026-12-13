import OptimalConvergenceRates.AverageCase.SphereGapSymmetry
import OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ProductCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Plane rotations of the variables preserve the entire sphere relaxation. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase

open QuarticConvergence SphereBallTransfers

def planeCoordinates {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (c s : R) (x : Fin n → R)
    (l : Fin n) : R :=
  if l = i then c*x i - s*x j else if l = j then s*x i + c*x j else x l

def planePullback {n : ℕ} (i j : Fin n) (θ : ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (planeCoordinates i j (C (Real.cos θ)) (C (Real.sin θ)) X)

theorem eval_planePullback {n : ℕ} (i j : Fin n) (θ : ℝ) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    eval x (planePullback i j θ p) = eval (planeCoordinates i j (Real.cos θ) (Real.sin θ) x) p := by
  rw [planePullback, aeval_def, algebraMap_eq, ← eval_assoc]
  apply congrArg (fun z ↦ eval z p)
  funext l
  simp only [Function.comp_apply, planeCoordinates]
  split_ifs <;> simp

private theorem plane_sq_sum {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c s : ℝ)
    (hc : c^2+s^2 = 1) (x : Fin n → ℝ) :
    ∑ l, (planeCoordinates i j c s x l)^2 = ∑ l, x l^2 := by
  classical
  let T := (univ.erase i).erase j
  have splitSum (f : Fin n → ℝ) : ∑ l, f l = (∑ l ∈ T, f l) + f j + f i := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      sum_erase_add _ _ (mem_univ i)]
  rw [splitSum, splitSum (fun l ↦ x l^2)]
  have he : ∑ l ∈ T, (planeCoordinates i j c s x l)^2 = ∑ l ∈ T, x l^2 := by
    apply sum_congr rfl
    intro l hl
    have hh := mem_erase.mp hl
    simp [planeCoordinates, hh.1, (mem_erase.mp hh.2).1]
  rw [he]
  simp only [planeCoordinates, if_true, hij.symm, if_false]
  linear_combination (x i^2+x j^2) * hc

private theorem plane_inverse {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) (x : Fin n → ℝ) :
    planeCoordinates i j (Real.cos (-θ)) (Real.sin (-θ))
      (planeCoordinates i j (Real.cos θ) (Real.sin θ) x) = x := by
  funext l
  have hc := Real.cos_sq_add_sin_sq θ
  by_cases hi : l = i
  · subst l
    simp [planeCoordinates, hij.symm]
    linear_combination x i * hc
  by_cases hj : l = j
  · subst l
    simp [planeCoordinates, hij.symm]
    linear_combination x j * hc
  simp [planeCoordinates, hi, hj]

theorem planePullback_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : planePullback i j θ (planePullback i j (-θ) p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_planePullback, eval_planePullback, plane_inverse hij]

theorem planePullback_quadratic {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    planePullback i j θ (sphereQuadratic n) = sphereQuadratic n := by
  apply MvPolynomial.funext
  intro x
  rw [eval_planePullback]
  simpa only [sphereQuadratic, map_sum, map_pow, eval_X] using
    plane_sq_sum hij (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ) x

theorem planePullback_degree {n : ℕ} (i j : Fin n) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (planePullback i j θ p).totalDegree ≤ p.totalDegree := by
  have hlin (c : ℝ) (l : Fin n) : (C c * X l : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
    simpa using totalDegree_mul (C c) (X l : MvPolynomial (Fin n) ℝ)
  apply (totalDegree_aeval_le_mul_general (d := 1) _ ?_ p).trans (by simp)
  intro l
  unfold planeCoordinates
  split_ifs
  · exact (totalDegree_sub ..).trans (max_le (hlin ..) (hlin ..))
  · exact (totalDegree_add ..).trans (max_le (hlin ..) (hlin ..))
  · simp

private theorem plane_feasible {n k : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    {p : MvPolynomial (Fin n) ℝ} {a : ℝ} (ha : a ∈ sphereSOSFeasible p k) :
    a ∈ sphereSOSFeasible (planePullback i j θ p) k := by
  obtain ⟨m, q, v, he, hd⟩ := ha
  refine ⟨m, fun t ↦ planePullback i j θ (q t), planePullback i j θ v, ?_,
    fun t ↦ (planePullback_degree ..).trans (hd t)⟩
  have hC : planePullback i j θ (C a) = C a := (planePullback i j θ).commutes a
  have hf := congrArg (planePullback i j θ) he
  simpa only [map_sub, hC, map_add, map_sum, map_pow, map_mul, planePullback_quadratic hij,
    sphereRelation, map_one, AlgHom.commutes, algebraMap_eq] using hf

private theorem plane_min_le {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) : spherePolyMin p ≤ spherePolyMin (planePullback i j θ p) := by
  obtain ⟨x, hx, hp⟩ := spherePolyMin_mem hn (planePullback i j θ p)
  let y := planeCoordinates i j (Real.cos θ) (Real.sin θ) x
  have hy : y ∈ sphereSet n := by
    change eval x (sphereQuadratic n) = 1 at hx
    change eval y (sphereQuadratic n) = 1
    rwa [← eval_planePullback, planePullback_quadratic hij]
  rw [← hp, eval_planePullback]
  exact spherePolyMin_le_eval p y hy

theorem sphereSOSError_planePullback {n : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) (θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    sphereSOSError (planePullback i j θ p) k = sphereSOSError p k := by
  have hcancel : planePullback i j (-θ) (planePullback i j θ p) = p := by
    simpa using planePullback_cancel hij (-θ) p
  have hmin := plane_min_le hn hij (-θ) (planePullback i j θ p)
  rw [hcancel] at hmin
  have hfeas : sphereSOSFeasible (planePullback i j θ p) k = sphereSOSFeasible p k := by
    ext a
    refine ⟨fun ha ↦ ?_, plane_feasible hij θ⟩
    simpa only [hcancel] using plane_feasible hij (-θ) ha
  rw [sphereSOSError, sphereSOSError, hfeas, le_antisymm hmin (plane_min_le hn hij θ p)]

end OptimalConvergenceRates.AverageCase
