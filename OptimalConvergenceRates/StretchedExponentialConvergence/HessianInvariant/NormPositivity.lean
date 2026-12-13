import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.Invariant
import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedNormPositivity

/-!
# Positive norm budgets from the local-minimum Hessian condition

A global minimum exists on the compact torus and is a local minimum. Testing the
positive Hessian there on one coordinate direction excludes constant lifts.
-/

noncomputable section

open MvPolynomial

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {t : ℝ}

theorem CubeLiftLocalMinHessian.periodicCosineLift_ne_const
    (h : CubeLiftLocalMinHessian p t) (hn : 0 < n) (ht : 0 < t) (c : ℝ) :
    periodicCosineLift p ≠ (fun _ ↦ c) := by
  intro hconst
  obtain ⟨z, hz⟩ := exists_cosineLift_eq_polyMin p
  have hzmin : IsMinOn (cosineLift p) Set.univ z := by
    intro y _
    rw [hz]
    exact polyMin_le_cosineLift p y
  obtain ⟨y, hy⟩ := exists_real_torus_representative z
  let i : Fin n := ⟨0, hn⟩
  let v : Fin n → ℝ := Pi.single i 1
  have hv := h z (hzmin.isLocalMin Filter.univ_mem) y hy v
  rw [hconst, iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)] at hv
  have hsum : (∑ j : Fin n, (v j) ^ 2) = (1 : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j hj hji
      simp [v, Pi.single_eq_of_ne hji]
    · simp
  simp only [hsum, mul_one, Pi.zero_apply, zero_apply] at hv
  exact (not_le_of_gt ht) hv

theorem CubeLiftLocalMinHessian.ne_const
    (h : CubeLiftLocalMinHessian p t) (hn : 0 < n) (ht : 0 < t) (c : ℝ) : p ≠ C c := by
  intro hp
  apply h.periodicCosineLift_ne_const hn ht c
  funext y
  simp only [hp, periodicCosineLift, eval_C]

theorem CubeLiftLocalMinHessian.centeredCubeFourierNorm_pos
    (h : CubeLiftLocalMinHessian p t) (hn : 0 < n) (ht : 0 < t) :
    0 < centeredCubeFourierNorm p := by
  by_contra hnorm
  have hnorm' : centeredCubeFourierNorm p ≤ 0 := le_of_not_gt hnorm
  apply h.periodicCosineLift_ne_const hn ht (polyMin p)
  funext y
  have hy := (abs_centeredCosineLift_le_centeredCubeFourierNorm p
    (fun i ↦ (y i : UnitAddCircle))).trans hnorm'
  have heq := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
  simpa only [centeredCosineLift, cosineLift_coe, sub_eq_zero] using heq

theorem CubeLiftLocalMinHessian.cubeFourierNorm_pos
    (h : CubeLiftLocalMinHessian p t) (hn : 0 < n) (ht : 0 < t) :
    0 < cubeFourierNorm p := by
  have hcenter := h.centeredCubeFourierNorm_pos hn ht
  have hbound := centeredCubeFourierNorm_le_two_mul p
  linarith

theorem CubeLiftLocalMinHessian.polySupNorm_pos
    (h : CubeLiftLocalMinHessian p t) (hn : 0 < n) (ht : 0 < t) :
    0 < polySupNorm p := by
  have hbound := cubeFourierNorm_le_sqrt_mul_polySupNorm p p.totalDegree le_rfl
  have hprod : 0 < Real.sqrt (((2 * p.totalDegree + 1) ^ n : ℕ) : ℝ) * polySupNorm p :=
    (h.cubeFourierNorm_pos hn ht).trans_le hbound
  exact pos_of_mul_pos_right hprod (Real.sqrt_nonneg _)

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
