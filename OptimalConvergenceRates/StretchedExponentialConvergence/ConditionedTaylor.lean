import OptimalConvergenceRates.StretchedExponentialConvergence.Conditioning
import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylorMatrix
import OptimalConvergenceRates.StretchedExponentialConvergence.LocalTaylorJets
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Explicit Taylor matrix bounds from geometric conditioning

Real-coordinate segments in the radius-`α` open box project into the conditioned
torus ball. Coordinate Hessian bounds give an explicit Euclidean quadratic upper
bound, while conditioning gives the lower bound. Integration introduces the exact
factor one half used by the local triangular factors.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open Matrix Finset Metric Set
open AverageCase.UpperBounds

variable {n : ℕ}

/-- Projection to the unit circle cannot increase the distance between real representatives. -/
theorem dist_unitCircle_coe_le (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (m := a - b)).trans_eq (Real.norm_eq_abs _)

/-- Every segment from the center to a point of the open coordinate box stays
in its torus ball. -/
theorem torus_segment_mem_ball (w v : Fin n → ℝ) {α t : ℝ}
    (hα : 0 < α) (hv : ∀ i, |v i| < α) (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun i ↦ ((w + t • v) i : UnitAddCircle)) ∈
      ball (fun i ↦ (w i : UnitAddCircle)) α := by
  apply (dist_pi_lt_iff hα).2
  intro i
  apply (dist_unitCircle_coe_le _ _).trans_lt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hv i)

/-- Representative-independent form of segment containment. -/
theorem torus_segment_mem_ball_of_representative (z : UnitAddTorus (Fin n))
    (w v : Fin n → ℝ) (hw : (fun i ↦ (w i : UnitAddCircle)) = z)
    {α t : ℝ} (hα : 0 < α) (hv : ∀ i, |v i| < α) (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun i ↦ ((w + t • v) i : UnitAddCircle)) ∈ ball z α := by
  simpa only [hw] using torus_segment_mem_ball w v hα hv ht

/-- A coordinatewise entry bound costs at most the dimension in a Euclidean quadratic bound. -/
theorem dotProduct_mulVec_le_of_abs_entry_le (A : Matrix (Fin n) (Fin n) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) (v : Fin n → ℝ) :
    dotProduct v (A.mulVec v) ≤ ((n : ℝ) * M) * dotProduct v v := by
  have hcs : (∑ i, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i, (v i) ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  have hsum : (∑ i, ∑ j, |v i| * (M * |v j|)) = M * (∑ i, |v i|) ^ 2 := by
    rw [pow_two]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  calc
    dotProduct v (A.mulVec v) ≤ |dotProduct v (A.mulVec v)| := le_abs_self _
    _ ≤ ∑ i, ∑ j, |v i| * (|A i j| * |v j|) := by
      simp only [dotProduct, Matrix.mulVec, mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun j ↦ v i * (A i j * v j)) univ
    _ ≤ ∑ i, ∑ j, |v i| * (M * |v j|) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)) (abs_nonneg _)
    _ = M * (∑ i, |v i|) ^ 2 := hsum
    _ ≤ M * ((n : ℝ) * ∑ i, (v i) ^ 2) := mul_le_mul_of_nonneg_left hcs hM
    _ = ((n : ℝ) * M) * dotProduct v v := by simp only [dotProduct, pow_two]; ring

/-- The explicit Euclidean Hessian upper bound obtained from the centered Fourier budget. -/
def conditionedHessianUpper (n D : ℕ) (U : ℝ) : ℝ :=
  (n : ℝ) * U * (2 * Real.pi * D) ^ 2

theorem conditionedHessianUpper_nonneg (n D : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ conditionedHessianUpper n D U := by
  unfold conditionedHessianUpper
  positivity

namespace ConditionedMinimizers

variable {p : MvPolynomial (Fin n) ℝ} {Z : Finset (UnitAddTorus (Fin n))}
  {α β lam : ℝ}

/-- Conditioning and a centered Fourier budget provide explicit spectral bounds at every point
of a conditioned torus neighborhood. -/
theorem hessianMatrix_hasQuadraticBounds (hZ : ConditionedMinimizers p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (y : Fin n → ℝ)
    (hy : (fun i ↦ (y i : UnitAddCircle)) ∈ ball z α)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) :
    Matrix.HasQuadraticBounds lam (conditionedHessianUpper n D U)
      (hessianMatrix (periodicCosineLift p) y) := by
  refine ⟨hessianMatrix_isHermitian (contDiff_periodicCosineLift p 2) y, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [dotProduct_hessianMatrix_mulVec]
    simpa only [dotProduct, pow_two, iteratedFDeriv_two_apply] using hZ.hessian z hz y hy v
  · have h := dotProduct_mulVec_le_of_abs_entry_le
      (hessianMatrix (periodicCosineLift p) y)
      (mul_nonneg hU (sq_nonneg (2 * Real.pi * D)))
      (abs_hessianMatrix_periodicCosineLift_le p hD hU hbudget y) v
    simpa only [conditionedHessianUpper, mul_assoc] using h

/-- A real segment in the radius-`α` coordinate box stays within the same explicit
spectral bounds. -/
theorem hessianMatrix_segment_hasQuadraticBounds (hZ : ConditionedMinimizers p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (w v : Fin n → ℝ)
    (hw : (fun i ↦ (w i : UnitAddCircle)) = z) (hα : 0 < α)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hv : ∀ i, |v i| < α)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.HasQuadraticBounds lam (conditionedHessianUpper n D U)
      (hessianMatrix (periodicCosineLift p) (w + t • v)) :=
  hZ.hessianMatrix_hasQuadraticBounds hz (w + t • v)
    (torus_segment_mem_ball_of_representative z w v hw hα hv ht) hD hU hbudget

/-- The actual integrated Hessian has the precise lower margin `lam/2` and a parameter-only
upper bound throughout the open coordinate box. -/
theorem integratedHessianMatrix_hasQuadraticBounds (hZ : ConditionedMinimizers p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (w v : Fin n → ℝ)
    (hw : (fun i ↦ (w i : UnitAddCircle)) = z) (hα : 0 < α)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hv : ∀ i, |v i| < α) :
    Matrix.HasQuadraticBounds (lam / 2) (conditionedHessianUpper n D U / 2)
      (integratedHessianMatrix (periodicCosineLift p) w v) :=
  StretchedExponentialConvergence.integratedHessianMatrix_hasQuadraticBounds
    (contDiff_periodicCosineLift p 2) w v
    (hZ.hessianMatrix_segment_hasQuadraticBounds hz w v hw hα hD hU hbudget hv)

/-- The real representative of a conditioned minimizer is an actual minimizing point. -/
theorem periodicCosineLift_eq_min (hZ : ConditionedMinimizers p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (w : Fin n → ℝ)
    (hw : (fun i ↦ (w i : UnitAddCircle)) = z) : periodicCosineLift p w = polyMin p := by
  rw [← cosineLift_coe, hw]
  exact (hZ.minimum_iff z).2 hz

/-- Exact local rows with the fixed safe scalar shift `lam/8`; no unspecified spectral bound
or choice of shift survives in the statement. -/
theorem periodicCosineLift_sub_min_eq_sum_triangularRows
    (hZ : ConditionedMinimizers p Z α β lam)
    {z : UnitAddTorus (Fin n)} (hz : z ∈ Z) (w v : Fin n → ℝ)
    (hw : (fun i ↦ (w i : UnitAddCircle)) = z) (hα : 0 < α) (hlam : 0 < lam)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (hv : ∀ i, |v i| < α) :
    periodicCosineLift p (w + v) - polyMin p =
      ∑ r : Fin n, (dotProduct (scalarTriangularRows n (lam / 8)
        (integratedHessianMatrix (periodicCosineLift p) w) r v) v) ^ 2 :=
  StretchedExponentialConvergence.periodicCosineLift_sub_min_eq_sum_triangularRows p w v
    (hZ.periodicCosineLift_eq_min hz w hw) (by positivity) (by linarith)
    (hZ.integratedHessianMatrix_hasQuadraticBounds hz w v hw hα hD hU hbudget hv)

end ConditionedMinimizers

end OptimalConvergenceRates.StretchedExponentialConvergence
