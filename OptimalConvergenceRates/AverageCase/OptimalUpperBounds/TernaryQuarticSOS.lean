import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticPencil
import OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Reflection

/-! Quadratic squares for a globally nonnegative homogeneous ternary quartic. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def reflectionCoords (a : Fin 3 → ℝ) (i : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  C (2 * a i) * (∑ j, C (a j) * X j) - X i

private theorem reflectionCoords_homogeneous (a : Fin 3 → ℝ) (i : Fin 3) :
    (reflectionCoords a i).IsHomogeneous 1 :=
  ((IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X (R := ℝ) j).C_mul (a j))).C_mul _).sub
    (isHomogeneous_X (R := ℝ) i)

private def reflect (a : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ := aeval (reflectionCoords a)

private theorem homogeneous_reflect {q : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hq : q.IsHomogeneous d)
    (a : Fin 3 → ℝ) : (reflect a q).IsHomogeneous d := by
  change (eval₂ C (reflectionCoords a) q).IsHomogeneous d
  simpa only [one_mul] using hq.eval₂ (C : ℝ →+* MvPolynomial (Fin 3) ℝ)
    (reflectionCoords a) (fun c ↦ isHomogeneous_C _ c) (reflectionCoords_homogeneous a)

private theorem eval_reflect (a x : Fin 3 → ℝ) (q : MvPolynomial (Fin 3) ℝ) :
    eval x (reflect a q) = eval (sphereAxialReflectionRaw a x) q := by
  change eval x (eval₂ C (reflectionCoords a) q) = _
  rw [← eval_assoc]
  apply congrArg (fun v ↦ eval v q)
  funext i
  simp [reflectionCoords, sphereAxialReflectionRaw, mul_comm, mul_assoc, mul_left_comm]

private theorem reflect_twice (a : sphereSet 3) (q : MvPolynomial (Fin 3) ℝ) :
    reflect a.val (reflect a.val q) = q := by
  apply MvPolynomial.funext
  intro x
  rw [eval_reflect, eval_reflect]
  apply congrArg (fun v ↦ eval v q)
  funext i
  change 2 * (∑ j, sphereAxialReflectionRaw a.val x j * a.val j) * a.val i -
    sphereAxialReflectionRaw a.val x i = x i
  rw [sum_sphereAxialReflectionRaw_mul_axis a.property]
  unfold sphereAxialReflectionRaw
  ring

private theorem homogeneous_nonneg_of_sphere {q : MvPolynomial (Fin 3) ℝ} (hd : q.IsHomogeneous 4)
    (hp : ∀ x ∈ sphereSet 3, 0 ≤ eval x q) (y : Fin 3 → ℝ) : 0 ≤ eval y q := by
  let t := Real.sqrt (∑ i, y i ^ 2)
  have ht : t ^ 2 = ∑ i, y i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hz : t = 0
  · have hy (i : Fin 3) : y i = 0 := by
      have hh := single_le_sum (s := (univ : Finset (Fin 3))) (f := fun i ↦ y i ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i)
      nlinarith [sq_nonneg (y i)]
    have he := Kostlan.eval_scaled_argument hd y 0
    have heq : y = fun _ ↦ 0 := funext hy
    rw [heq]
    simpa using he.ge
  let x (i : Fin 3) := y i / t
  have hx : x ∈ sphereSet 3 := by
    change eval x (∑ i, X i ^ 2 : MvPolynomial (Fin 3) ℝ) = 1
    simp only [map_sum, map_pow, eval_X, x, div_pow, ← sum_div, ← ht, div_self (pow_ne_zero _ hz)]
  have he : (fun i ↦ t * x i) = y := by funext i; dsimp [x]; field_simp
  rw [← he, Kostlan.eval_scaled_argument hd]
  exact mul_nonneg (by positivity) (hp x hx)

/-- Every nonnegative ternary quartic is a sum of at most six homogeneous quadratic squares. -/
theorem ternary_quartic_sos {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4)
    (hp : ∀ x, 0 ≤ eval x p) :
    ∃ r : ℕ, r ≤ 6 ∧ ∃ q : Fin r → MvPolynomial (Fin 3) ℝ,
      (∀ i, (q i).IsHomogeneous 2) ∧ p = ∑ i, (q i) ^ 2 := by
  let t := spherePolyMin p
  let ρ := sphereQuadratic 3
  have hρ : ρ.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i 2
  obtain ⟨x, hx, hmin⟩ := spherePolyMin_mem (by decide) p
  have ht : 0 ≤ t := (hp x).trans_eq hmin
  let g := p - C t * ρ ^ 2
  have dg : g.IsHomogeneous 4 := hd.sub ((hρ.pow 2).C_mul _)
  have hval (y : Fin 3 → ℝ) (hy : y ∈ sphereSet 3) : eval y g = eval y p - t := by
    change eval y ρ = 1 at hy
    simp [g, hy]
  have hg (y : Fin 3 → ℝ) : 0 ≤ eval y g :=
    homogeneous_nonneg_of_sphere dg (fun v hv ↦ (hval v hv).symm ▸ sub_nonneg.mpr
      (spherePolyMin_le_eval p v hv)) y
  let e : Fin 3 → ℝ := ![0,0,1]
  have he : e ∈ sphereSet 3 := by norm_num [sphereSet, sphereQuadratic, Fin.sum_univ_three, e]
  obtain ⟨a, ha⟩ := exists_sphereAxialReflection_eq (by decide) ⟨e, he⟩ ⟨x, hx⟩
  have hmap : sphereAxialReflectionRaw a.val e = x := congrArg Subtype.val ha
  have hz : eval e (reflect a.val g) = 0 := by
    rw [eval_reflect, hmap, hval _ hx, hmin, sub_self]
  obtain ⟨r, hr, u, du, hu⟩ := quartic_sos_at_pole_zero (homogeneous_reflect dg a.val) hz
    (fun v ↦ (eval_reflect _ _ _).symm ▸ hg _)
  let u₀ := C (Real.sqrt t) * ρ
  let u' (i : Fin r) := reflect a.val (u i)
  refine ⟨r + 1, by omega, Fin.cons u₀ u', ?_, ?_⟩
  · exact Fin.cases (hρ.C_mul _) (fun i ↦ homogeneous_reflect (du i) a.val)
  · have hgu := congrArg (reflect a.val) hu
    change reflect a.val (reflect a.val g) = reflect a.val (∑ i, (u i) ^ 2) at hgu
    rw [reflect_twice, map_sum] at hgu
    simp only [map_pow] at hgu
    rw [Fin.sum_univ_succ]
    change p = u₀ ^ 2 + ∑ i, (reflect a.val (u i)) ^ 2
    rw [← hgu]
    have hs : C (Real.sqrt t) ^ 2 = (C t : MvPolynomial (Fin 3) ℝ) := by
      rw [← map_pow, Real.sq_sqrt ht]
    dsimp [u₀, g]
    rw [mul_pow, hs]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
