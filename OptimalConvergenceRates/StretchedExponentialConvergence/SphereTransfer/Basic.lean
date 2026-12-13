import OptimalConvergenceRates.AverageCase.Kostlan.EvaluationKernel
import OptimalConvergenceRates.BaldiSlot2024.ScaledSchmudgen

/-!
# Radial extension of an even homogeneous sphere objective

The extension is optimized on the larger cube `[-2,2]^n`. Restricting it back to the
unit sphere recovers the centered objective. Scaling the variables by two makes it
an objective for the existing standard-cube hierarchy.
-/

noncomputable section

open MvPolynomial Finset
open scoped BigOperators

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan QuarticConvergence SphereBallTransfers

/-- The radial penalty for an even form of degree `2*d`, centered at its sphere minimum. -/
def spherePenalty {n d : ℕ} (G : Form n (2 * d)) : MvPolynomial (Fin n) ℝ :=
  G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) * sphereQuadratic n ^ d +
    C (2 * (d : ℝ)) * sphereRelation n ^ 2

/-- The same penalized objective on the standard cube, by the substitution `x = 2*y`. -/
def sphereCubePolynomial {n d : ℕ} (G : Form n (2 * d)) : MvPolynomial (Fin n) ℝ :=
  polyScale 2 (spherePenalty G)

/-- A degree bound for the extension, including its quartic radial penalty. -/
def sphereTransferDegree (d : ℕ) : ℕ := max (2 * d) 4

/-- A uniform cube supremum-norm budget when the sphere supremum norm is at most one. -/
def sphereTransferNormBudget (n d : ℕ) : ℝ :=
  2 * (4 * (n : ℝ)) ^ d + 2 * (d : ℝ) * (4 * (n : ℝ) + 1) ^ 2 + 1

/-- The loss in tangential curvature between the sphere and the radial extension. -/
def sphereTransferCurvature (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ (d - 1)

theorem eval_spherePenalty {n d : ℕ} (G : Form n (2 * d)) (x : Fin n → ℝ) :
    MvPolynomial.eval x (spherePenalty G) =
      G.eval x - spherePolyMin G.toMvPolynomial * (∑ i, x i ^ 2) ^ d +
        2 * (d : ℝ) * ((∑ i, x i ^ 2) - 1) ^ 2 := by
  simp [spherePenalty, sphereRelation, sphereQuadratic, Form.eval]

theorem eval_spherePenalty_on_sphere {n d : ℕ} (G : Form n (2 * d))
    {x : Fin n → ℝ} (hx : x ∈ sphereSet n) :
    MvPolynomial.eval x (spherePenalty G) = G.eval x - spherePolyMin G.toMvPolynomial := by
  have hxsum : ∑ i, x i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hx
  simp [eval_spherePenalty, hxsum]

theorem sphereTransferCurvature_pos (d : ℕ) : 0 < sphereTransferCurvature d := by
  unfold sphereTransferCurvature
  positivity

theorem sphereTransferCurvature_le_one (d : ℕ) : sphereTransferCurvature d ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Homogeneous evaluation along a radial line. -/
theorem form_eval_const_mul {n D : ℕ} (G : Form n D) (c : ℝ) (x : Fin n → ℝ) :
    G.eval (fun i ↦ c * x i) = c ^ D * G.eval x := by
  classical
  simp only [Form.eval_eq_sum, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_pow_eq_pow_sum, a.2]
  ring

/-- The radial description makes the sphere gap and the coercive penalty explicit. -/
theorem eval_spherePenalty_radial {n d : ℕ} (G : Form n (2 * d)) (ρ : ℝ)
    {u : Fin n → ℝ} (hu : u ∈ sphereSet n) :
    MvPolynomial.eval (fun i ↦ ρ * u i) (spherePenalty G) =
      ρ ^ (2 * d) * (G.eval u - spherePolyMin G.toMvPolynomial) +
        2 * (d : ℝ) * (ρ ^ 2 - 1) ^ 2 := by
  have hu' : ∑ i, u i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu
  rw [eval_spherePenalty, form_eval_const_mul]
  simp only [mul_pow, ← Finset.mul_sum, hu', mul_one, ← pow_mul]
  ring

theorem spherePenalty_totalDegree_le {n d : ℕ} (G : Form n (2 * d)) :
    (spherePenalty G).totalDegree ≤ sphereTransferDegree d := by
  have hq : (sphereQuadratic n).totalDegree ≤ 2 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    simp
  have hr : (sphereRelation n).totalDegree ≤ 2 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le hq (by simp))
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact G.toMvPolynomial_totalDegree_le.trans (le_max_left _ _)
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp only [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left d hq).trans (by simp [sphereTransferDegree, mul_comm]))
  · apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left 2 hr).trans (by simp [sphereTransferDegree]))

theorem sphereCubePolynomial_totalDegree_le {n d : ℕ} (G : Form n (2 * d)) :
    (sphereCubePolynomial G).totalDegree ≤ sphereTransferDegree d :=
  (polyScale_totalDegree_le 2 (spherePenalty G)).trans (spherePenalty_totalDegree_le G)

/-- Restricting the extension to the sphere changes only the ideal multiplier. -/
theorem spherePenalty_eq_centered_add_relation {n d : ℕ} (G : Form n (2 * d)) :
    ∃ h, spherePenalty G = G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) +
      sphereRelation n * h := by
  obtain ⟨h, hh⟩ := sub_dvd_pow_sub_pow (sphereQuadratic n)
    (1 : MvPolynomial (Fin n) ℝ) d
  refine ⟨-C (spherePolyMin G.toMvPolynomial) * h +
    C (2 * (d : ℝ)) * sphereRelation n, ?_⟩
  have heq : sphereQuadratic n ^ d = 1 + sphereRelation n * h := by
    simpa only [one_pow, sphereRelation, sub_eq_iff_eq_add, add_comm] using hh
  unfold spherePenalty
  rw [heq]
  ring

/-- Every nonzero ambient point has a positive radius and a direction on the unit sphere. -/
theorem exists_positive_radial_representation {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ u ∈ sphereSet n, x = fun i ↦ ρ * u i := by
  classical
  have hsum : 0 < ∑ i, x i ^ 2 := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
    intro heq
    apply hx
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ sq_nonneg (x j))).mp heq.symm
    exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))
  let ρ := Real.sqrt (∑ i, x i ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hsum
  have hρsq : ρ ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hsum.le
  refine ⟨ρ, hρ, fun i ↦ x i / ρ, ?_, ?_⟩
  · change MvPolynomial.eval _ (sphereQuadratic n) = 1
    simp only [sphereQuadratic, map_sum, map_pow, eval_X, div_pow, ← Finset.sum_div]
    rw [← hρsq]
    exact div_self (pow_ne_zero _ hρ.ne')
  · funext i
    exact (mul_div_cancel₀ (x i) hρ.ne').symm.trans (by ring)

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
