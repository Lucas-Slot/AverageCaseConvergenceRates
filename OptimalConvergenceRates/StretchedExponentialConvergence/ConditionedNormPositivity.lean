import OptimalConvergenceRates.StretchedExponentialConvergence.Conditioning
import OptimalConvergenceRates.StretchedExponentialConvergence.FourierNorm

/-!
# Positivity of the polynomial norm parameters

The positive Hessian hypothesis excludes constant lifts. Thus the exact norm budgets
in the public theorems are positive without additional assumptions on the polynomial.
-/

noncomputable section

open MvPolynomial Metric

namespace OptimalConvergenceRates.StretchedExponentialConvergence

variable {n : ℕ}

theorem CubeLiftConditioned.periodicCosineLift_ne_const
    {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (h : CubeLiftConditioned p α β lam) (hn : 0 < n) (c : ℝ) :
    periodicCosineLift p ≠ (fun _ ↦ c) := by
  intro hconst
  obtain ⟨Z, hZ⟩ := h.minimizers
  obtain ⟨z, hz⟩ := hZ.nonempty
  obtain ⟨y, hy⟩ := exists_real_torus_representative z
  have hyball : (fun i ↦ (y i : UnitAddCircle)) ∈ ball z α := by
    rw [hy]
    exact mem_ball_self h.radius_pos
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i 1
  have hv := hZ.hessian z hz y hyball v
  rw [hconst, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)] at hv
  have hsum : (∑ j : Fin n, (v j) ^ 2) = (1 : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j hj hji
      simp [v, Pi.single_eq_of_ne hji]
    · simp
  simp only [hsum, mul_one, Pi.zero_apply, zero_apply] at hv
  exact (not_le_of_gt h.hessian_pos) hv

theorem abs_centeredCosineLift_le_centeredCubeFourierNorm
    (p : MvPolynomial (Fin n) ℝ) (y : UnitAddTorus (Fin n)) :
    |centeredCosineLift p y| ≤ centeredCubeFourierNorm p := by
  have hh : |cosineLift (p - C (polyMin p)) y| ≤ centeredCubeFourierNorm p := by
    simpa only [complexCosineLift, Complex.norm_real, Real.norm_eq_abs,
      centeredCubeFourierNorm] using
        norm_complexCosineLift_le_cubeFourierNorm (p - C (polyMin p)) y
  rw [cosineLift_sub_polyMin p] at hh
  exact hh

theorem CubeLiftConditioned.centeredCubeFourierNorm_pos
    {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (h : CubeLiftConditioned p α β lam) (hn : 0 < n) :
    0 < centeredCubeFourierNorm p := by
  by_contra hnorm
  have hnorm' : centeredCubeFourierNorm p ≤ 0 := le_of_not_gt hnorm
  apply h.periodicCosineLift_ne_const hn (polyMin p)
  funext y
  have hy := (abs_centeredCosineLift_le_centeredCubeFourierNorm p
    (fun i ↦ (y i : UnitAddCircle))).trans hnorm'
  have heq := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
  simpa only [centeredCosineLift, cosineLift_coe, sub_eq_zero] using heq

theorem CubeLiftConditioned.cubeFourierNorm_pos
    {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (h : CubeLiftConditioned p α β lam) (hn : 0 < n) : 0 < cubeFourierNorm p := by
  have hcenter := h.centeredCubeFourierNorm_pos hn
  have hbound := centeredCubeFourierNorm_le_two_mul p
  linarith

theorem CubeLiftConditioned.polySupNorm_pos
    {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (h : CubeLiftConditioned p α β lam) (hn : 0 < n) : 0 < polySupNorm p := by
  have hbound := cubeFourierNorm_le_sqrt_mul_polySupNorm p p.totalDegree le_rfl
  have hprod : 0 < Real.sqrt (((2 * p.totalDegree + 1) ^ n : ℕ) : ℝ) * polySupNorm p :=
    (h.cubeFourierNorm_pos hn).trans_le hbound
  exact pos_of_mul_pos_right hprod (Real.sqrt_nonneg _)

end OptimalConvergenceRates.StretchedExponentialConvergence
