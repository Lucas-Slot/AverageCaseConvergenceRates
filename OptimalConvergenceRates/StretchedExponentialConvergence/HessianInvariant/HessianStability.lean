import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.Invariant
import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedTaylor
import OptimalConvergenceRates.StretchedExponentialConvergence.PeriodicLocalFactors
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Uniform Hessian stability

The finite Fourier support gives a global Lipschitz bound for Hessian quadratic forms.
The sup metric on the torus is handled by real representatives of minimal displacement.
-/

noncomputable section

open MvPolynomial Matrix Finset Metric Set
open scoped Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

variable {n : ℕ}

theorem contDiff_hessianMatrix_periodicCosineLift_entry
    (p : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun y ↦ hessianMatrix (periodicCosineLift p) y i j) := by
  exact (((contDiff_periodicCosineLift p 3).fderiv_right (m := 2) (by norm_num)
    ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const |>.clm_apply contDiff_const

/-- A linear functional is bounded by the sum of its coordinate bounds. -/
theorem norm_linear_le_of_basis_bound (L : (Fin n → ℝ) →L[ℝ] ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hL : ∀ i, |L (Pi.single i 1)| ≤ M) : ‖L‖ ≤ n * M := by
  apply L.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg n) hM)
  intro v
  rw [congrArg L (pi_eq_sum_univ' v), map_sum]
  simp only [map_smul, smul_eq_mul, Real.norm_eq_abs]
  calc
    |∑ i, v i * L (Pi.single i 1)| ≤ ∑ i, |v i * L (Pi.single i 1)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖v‖ * M := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (hL i) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * M * ‖v‖ := by simp; ring

theorem norm_fderiv_hessianMatrix_entry_le (p : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (y : Fin n → ℝ) (i j : Fin n) :
    ‖fderiv ℝ (fun x ↦ hessianMatrix (periodicCosineLift p) x i j) y‖ ≤
      n * (U * (2 * Real.pi * D) ^ 3) := by
  apply norm_linear_le_of_basis_bound _ (by positivity)
  intro l
  let F := fun x ↦ hessianMatrix (periodicCosineLift p) x i j
  have hF : Differentiable ℝ F :=
    (contDiff_hessianMatrix_periodicCosineLift_entry p i j).differentiable (by norm_num)
  have hline : HasDerivAt (fun a : ℝ ↦ y + a • Pi.single l 1) (Pi.single l 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single l 1)).const_add y
  have hd := ((hF (y + 0 • Pi.single l 1)).hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  simp only [zero_smul, add_zero, Function.comp_def, F] at hd
  have hb := abs_iteratedDeriv_hessianMatrix_periodicCosineLift_coordinate_le
    p hD hU hbudget y i j l 1 0
  simpa only [iteratedDeriv_one, hd] using hb

theorem abs_hessianMatrix_entry_sub_le (p : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (x y : Fin n → ℝ) (i j : Fin n) :
    |hessianMatrix (periodicCosineLift p) y i j -
      hessianMatrix (periodicCosineLift p) x i j| ≤
      (n * (U * (2 * Real.pi * D) ^ 3)) * ‖y - x‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (contDiff_hessianMatrix_periodicCosineLift_entry p i j).differentiable
        (by norm_num) x)
      (fun x _ ↦ norm_fderiv_hessianMatrix_entry_le p hD hU hbudget x i j)
      (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ)))
      (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using h

/-- The quadratic perturbation estimate uses the Euclidean quadratic form. -/
theorem hessianMatrix_quadratic_sub_le (p : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (x y v : Fin n → ℝ) :
    dotProduct v ((hessianMatrix (periodicCosineLift p) y).mulVec v) -
      dotProduct v ((hessianMatrix (periodicCosineLift p) x).mulVec v) ≤
      hessianLipschitzBudget n D U * ‖y - x‖ * dotProduct v v := by
  have h := dotProduct_mulVec_le_of_abs_entry_le
    (hessianMatrix (periodicCosineLift p) y - hessianMatrix (periodicCosineLift p) x)
    (by positivity : 0 ≤ (n : ℝ) * (U * (2 * Real.pi * D) ^ 3) * ‖y - x‖)
    (fun i j ↦ abs_hessianMatrix_entry_sub_le p hD hU hbudget x y i j) v
  simpa only [Matrix.sub_mulVec, dotProduct_sub, hessianLipschitzBudget,
    pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- A shortest real displacement realizes the sup metric on the torus. -/
theorem exists_real_torus_displacement (z y : UnitAddTorus (Fin n)) :
    ∃ v : Fin n → ℝ, (fun i ↦ (v i : UnitAddCircle)) = y - z ∧ ‖v‖ = dist y z := by
  obtain ⟨v, hv, hvhalf⟩ := exists_centered_torus_representative (y - z)
  refine ⟨v, hv, ?_⟩
  have hc (i : Fin n) : ‖(v i : UnitAddCircle)‖ = ‖v i‖ := by
    rw [Real.norm_eq_abs]
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr (by simpa using hvhalf i)
  rw [dist_eq_norm, ← hv]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [← hc i]
    exact norm_le_pi_norm (fun j ↦ (v j : UnitAddCircle)) i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [hc i]
    exact norm_le_pi_norm v i

/-- Choose a representative of a center nearest to a given real point. -/
theorem exists_nearby_real_torus_representative (z : UnitAddTorus (Fin n)) (y : Fin n → ℝ) :
    ∃ x : Fin n → ℝ, (fun i ↦ (x i : UnitAddCircle)) = z ∧
      ‖y - x‖ = dist (fun i ↦ (y i : UnitAddCircle)) z := by
  obtain ⟨v, hv, hnorm⟩ := exists_real_torus_displacement z (fun i ↦ (y i : UnitAddCircle))
  refine ⟨y - v, ?_, ?_⟩
  · ext i
    have hi := congrFun hv i
    simp only [Pi.sub_apply] at hi ⊢
    rw [AddCircle.coe_sub, hi]
    abel
  · simpa only [sub_sub_cancel] using hnorm

theorem hessianLipschitzBudget_mul_four_radius_le (n D : ℕ) {U t : ℝ}
    (hU : 0 ≤ U) (ht : 0 ≤ t) :
    hessianLipschitzBudget n D U * (4 * hessianRadius n D U t) ≤ t / 2 := by
  have hM := hessianLipschitzBudget_nonneg n D hU
  have hden : 0 < 16 * (1 + hessianLipschitzBudget n D U) := by positivity
  unfold hessianRadius
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hden]
  nlinarith [mul_nonneg ht hM]

/-- The pointwise Hessian hypothesis propagates to a buffered torus neighborhood. -/
theorem CubeLiftLocalMinHessian.hessian_on_ball
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z) (y : Fin n → ℝ)
    (hy : (fun i ↦ (y i : UnitAddCircle)) ∈ ball z (4 * hessianRadius n D U t)) :
    PeriodicHessianLowerBound p (t / 2) y := by
  obtain ⟨x, hx, hxy⟩ := exists_nearby_real_torus_representative z y
  have hcenter := h z hz x hx
  have hdist : ‖x - y‖ ≤ 4 * hessianRadius n D U t := by
    rw [norm_sub_rev, hxy]
    exact le_of_lt hy
  have hscale : hessianLipschitzBudget n D U * ‖x - y‖ ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hdist (hessianLipschitzBudget_nonneg n D hU)).trans
      (hessianLipschitzBudget_mul_four_radius_le n D hU ht.le)
  intro v
  have hdiff := hessianMatrix_quadratic_sub_le p hD hU hbudget y x v
  have hq : 0 ≤ dotProduct v v := by
    simp only [dotProduct]
    exact sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hprod := mul_le_mul_of_nonneg_right hscale hq
  have hbase := hcenter v
  rw [dotProduct_hessianMatrix_mulVec, dotProduct_hessianMatrix_mulVec] at hdiff
  simp only [dotProduct, ← pow_two, iteratedFDeriv_two_apply] at hdiff hprod hbase ⊢
  linarith

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
