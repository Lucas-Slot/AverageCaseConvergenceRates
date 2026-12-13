import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.GaussianMass
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.InfinitesimalRotations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Derivatives of the full moving family along its ordinary coordinate axes. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan SphereBallTransfers

private theorem rotateList_zero {h : ℕ} (p : MvPolynomial (Fin (4+h)) ℝ) (ms : List (Motion h)) :
    rotateList (fun _ ↦ 0) p ms = p := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [rotateList, ih, Motion.rotate_zero]

private theorem rotateList_single {h : ℕ} (m : Motion h) (t : ℝ)
    (p : MvPolynomial (Fin (4+h)) ℝ) (ms : List (Motion h)) (hn : ms.Nodup) :
    rotateList (fun k ↦ if k = m then t else 0) p ms = if m ∈ ms then m.rotate t p else p := by
  induction ms with
  | nil => simp [rotateList]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hn
    by_cases he : k = m
    · subst k
      simp [rotateList, ih hks, hk]
    · simp [rotateList, ih hks, he, Ne.symm he, Motion.rotate_zero]

private def axis {n D : ℕ} (a : MonomialIndex n D) : Form n D := Pi.single a 1

private theorem axis_apply {n D : ℕ} (a b : MonomialIndex n D) (t : ℝ) :
    (t • axis a) b = if b=a then t else 0 := by
  by_cases he : b=a <;> simp [he, axis, Pi.single_apply]

private theorem polynomial_axis {n D : ℕ} (a : MonomialIndex n D) (t : ℝ) :
    (t • axis a).toMvPolynomial = C t * Kostlan.monomial a := by
  rw [Form.toMvPolynomial, sum_eq_single a]
  · simp only [axis_apply, if_true]
  · intro b _ hba
    simp only [axis_apply, hba, if_false, map_zero, zero_mul]
  · simp

private theorem extend_axis {h D : ℕ} (a : MonomialIndex (4+h) D) (t : ℝ) :
    extendRetained (fun b ↦ (t • axis a) b.1) = if retained a then t • axis a else 0 := by
  funext k
  by_cases hk : k=a <;> by_cases ha : retained a <;> by_cases hkr : retained k <;>
    simp_all [extendRetained, axis, Pi.single_apply]

private theorem movingPolynomial_retained_axis {h d : ℕ} (hd : 2 ≤ d) (c : ℝ)
    (a : MonomialIndex (4+h) (2*d)) (ha : retained a) (t : ℝ) :
    movingPolynomial hd c 0 (t • axis a) =
      rescaledFamily h d c 0 + C t * Kostlan.monomial a := by
  have he (m : Motion h) : (t • axis a) (m.index (by omega)) = 0 := by
    rw [axis_apply, if_neg]
    exact fun H ↦ m.not_retained (by omega) (H ▸ ha)
  simp only [movingPolynomial, he, extend_axis, ha, if_true, rotateList_zero, map_zero, zero_mul, add_zero, polynomial_axis]

private theorem movingPolynomial_motion_axis {h d : ℕ} (hd : 2 ≤ d) (c : ℝ)
    (m : Motion h) (t : ℝ) :
    movingPolynomial hd c 0 (t • axis (m.index (by omega))) =
      m.rotate t (rescaledFamily h d c 0) +
      C (if m = .constant then t else 0) * sphereQuadratic (4+h)^d := by
  have he (k : Motion h) : (t • axis (m.index (D := 2*d) (by omega))) (k.index (by omega)) =
      if k=m then t else 0 := by
    rw [axis_apply]
    simp only [Motion.index_injective (by omega : 4 ≤ 2*d) |>.eq_iff]
  simp only [movingPolynomial, he, extend_axis, m.not_retained (by omega : 4 ≤ 2*d),
    if_false, Form.toMvPolynomial_zero, add_zero, rotateList_single m t _ _ univ.nodup_toList,
    mem_toList, mem_univ, if_true]
  by_cases hm : m = .constant <;> simp [hm, Ne.symm, *]

private theorem derivative_along_axis {h d : ℕ} (hd : 2 ≤ d) (c : ℝ)
    (a : MonomialIndex (4+h) (2*d)) (q : MvPolynomial (Fin (4+h)) ℝ)
    (hq : HasCoeffDeriv (fun t ↦ movingPolynomial hd c 0 (t • axis a)) q) :
    movingCoefficientDerivative hd c (axis a) = Form.ofPolynomial (2*d) q := by
  let F := movingFamily (h := h) hd c
  have hline : HasDerivAt (fun t : ℝ ↦ ((0:ℝ), t • axis a)) ((0:ℝ), axis a) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id' 0).smul_const (axis a))
  have hdF : DifferentiableAt ℝ F 0 := (smooth_movingFamily hd c).differentiable (by decide) 0
  have hdF' : HasDerivAt (fun t : ℝ ↦ F (0,t • axis a)) (movingCoefficientDerivative hd c (axis a)) 0 := by
    simpa [F, Function.comp_def, movingCoefficientDerivative] using
      hdF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp; rfl)
  have he : HasDerivAt (fun t : ℝ ↦ F (0,t • axis a)) (Form.ofPolynomial (2*d) q) 0 :=
    hasDerivAt_pi.mpr fun k ↦ hq (monomialFinsupp k)
  exact hdF'.deriv.symm.trans he.deriv

theorem derivative_retained_axis {h d : ℕ} (hd : 2 ≤ d) (c : ℝ)
    (a : MonomialIndex (4+h) (2*d)) (ha : retained a) :
    movingCoefficientDerivative hd c (Pi.single a 1) = Pi.single a 1 := by
  have hh : HasCoeffDeriv (fun t ↦ movingPolynomial hd c 0 (t • axis a)) (Kostlan.monomial a) := by
    simp_rw [movingPolynomial_retained_axis hd c a ha]
    simpa using (HasCoeffDeriv.const (rescaledFamily h d c 0)).add
      ((HasCoeffDeriv.scalar (n := 4+h) (hasDerivAt_id' (0:ℝ))).mul (HasCoeffDeriv.const (Kostlan.monomial a)))
  rw [show (Pi.single a 1 : Form (4+h) (2*d)) = axis a from rfl, derivative_along_axis hd c a _ hh]
  have he := polynomial_axis a 1
  simp only [one_smul, map_one, one_mul] at he
  rw [← he, Form.ofPolynomial_toMvPolynomial]

theorem derivative_motion_axis {h d : ℕ} (hd : 2 ≤ d) (c : ℝ) (m : Motion h) :
    movingCoefficientDerivative hd c (Pi.single (m.index (by omega)) 1) =
      Form.ofPolynomial (2*d) (m.column d c) := by
  apply derivative_along_axis
  simp_rw [movingPolynomial_motion_axis hd c m]
  cases m with
  | constant =>
    simpa [Motion.column, Motion.rotate] using (HasCoeffDeriv.const (rescaledFamily h d c 0)).add
      ((HasCoeffDeriv.scalar (n := 4+h) (hasDerivAt_id' (0:ℝ))).mul (HasCoeffDeriv.const (sphereQuadratic (4+h)^d)))
  | poleNormal j =>
    simpa [Motion.column, Motion.rotate] using planePullback_hasCoeffDeriv (pole_ne_normal h j) (rescaledFamily h d c 0)
  | softNormal i j =>
    simpa [Motion.column, Motion.rotate] using planePullback_hasCoeffDeriv (soft_ne_normal h i j) (rescaledFamily h d c 0)
  | poleSoft i =>
    simpa [Motion.column, Motion.rotate] using planePullback_hasCoeffDeriv (pole_ne_soft h i) (rescaledFamily h d c 0)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
