import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Basic

/-!
# Uniform bounds for the radial extension

The auxiliary cube objective has minimum zero and a norm budget depending only on
dimension and degree. The standard Kostlan evaluation kernel gives the sharp sphere
supremum-norm bound by the Bombieri--Weyl norm.
-/

noncomputable section

open MvPolynomial Finset
open scoped BigOperators InnerProductSpace

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan QuarticConvergence SphereBallTransfers

theorem abs_form_eval_le_bwNorm_on_sphere {n D : ℕ} (G : Form n D)
    {x : Fin n → ℝ} (hx : x ∈ sphereSet n) : |G.eval x| ≤ G.bwNorm := by
  have hxsum : dot x x = 1 := by
    simpa [sphereSet, sphereQuadratic, dot, pow_two] using hx
  have hnorm : ‖evaluationVector n D x‖ = 1 := by
    have hsq : ‖evaluationVector n D x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_evaluationVector, hxsum, one_pow]
    nlinarith [norm_nonneg (evaluationVector n D x)]
  have heval : G.eval x = ⟪evaluationVector n D x, formToStandard G⟫_ℝ := by
    rw [inner_evaluationVector_right]
    simp [evalStandard]
  rw [heval]
  calc
    |⟪evaluationVector n D x, formToStandard G⟫_ℝ| ≤
        ‖evaluationVector n D x‖ * ‖formToStandard G‖ := abs_real_inner_le_norm _ _
    _ = G.bwNorm := by
      rw [hnorm, one_mul, ← bwNorm_standardToForm, standardToForm_formToStandard]

theorem abs_spherePolyMin_le_one {n D : ℕ} (G : Form n D) (hn : 1 ≤ n)
    (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1) :
    |spherePolyMin G.toMvPolynomial| ≤ 1 := by
  obtain ⟨u, hu, heq⟩ := spherePolyMin_mem hn G.toMvPolynomial
  rw [← heq]
  exact hunit u hu

theorem sphereTransferNormBudget_pos (n d : ℕ) : 0 < sphereTransferNormBudget n d := by
  unfold sphereTransferNormBudget
  positivity

theorem form_eval_zero_of_degree_pos {n D : ℕ} (G : Form n D) (hD : 0 < D) :
    G.eval 0 = 0 := by
  have h := form_eval_const_mul G 0 (0 : Fin n → ℝ)
  have hz : (fun i : Fin n ↦ (0 : ℝ) * (0 : Fin n → ℝ) i) = 0 := by
    funext i
    simp
  rw [hz, zero_pow hD.ne', zero_mul] at h
  exact h

/-- The extension is nonnegative on all of ambient space. -/
theorem eval_spherePenalty_nonneg {n d : ℕ} (G : Form n (2 * d)) (hd : 1 ≤ d)
    (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x (spherePenalty G) := by
  by_cases hx : x = 0
  · subst x
    rw [eval_spherePenalty]
    simp [form_eval_zero_of_degree_pos G (by omega),
      zero_pow (by omega : d ≠ 0)]
  · obtain ⟨ρ, hρ, u, hu, rfl⟩ := exists_positive_radial_representation hx
    rw [eval_spherePenalty_radial G ρ hu]
    apply add_nonneg
    · exact mul_nonneg (pow_nonneg hρ.le _) (sub_nonneg.mpr
        (spherePolyMin_le_eval G.toMvPolynomial u hu))
    · positivity

/-- The minimum of the auxiliary standard-cube polynomial is exactly zero. -/
theorem polyMin_sphereCubePolynomial {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) : polyMin (sphereCubePolynomial G) = 0 := by
  obtain ⟨u, hu, heval⟩ := spherePolyMin_mem hn G.toMvPolynomial
  have hhalf : (fun i ↦ u i / 2) ∈ Hypercube n := by
    have hucube := sphereSet_subset_hypercube hu
    rw [Hypercube_mem_iff] at hucube ⊢
    intro i
    have hi := hucube i
    constructor <;> linarith [hi.1, hi.2]
  have hzero : MvPolynomial.eval (fun i ↦ u i / 2) (sphereCubePolynomial G) = 0 := by
    rw [sphereCubePolynomial, polyScale_eval]
    have heq : (fun i ↦ (2 : ℝ) * (u i / 2)) = u := by funext i; ring
    rw [heq, eval_spherePenalty_on_sphere G hu]
    exact sub_eq_zero.mpr heval
  apply le_antisymm
  · simpa [hzero] using polyMin_le_eval (sphereCubePolynomial G) _ hhalf
  · obtain ⟨x, _, hx⟩ := polyMin_mem (sphereCubePolynomial G)
    rw [← hx, sphereCubePolynomial, polyScale_eval]
    exact eval_spherePenalty_nonneg G hd _

theorem spherePenalty_abs_eval_le_budget {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ ScaledHypercube 2 n) :
    |MvPolynomial.eval x (spherePenalty G)| ≤ sphereTransferNormBudget n d := by
  rw [abs_of_nonneg (eval_spherePenalty_nonneg G hd x)]
  by_cases hxzero : x = 0
  · subst x
    simp only [eval_spherePenalty, Pi.zero_apply, zero_pow (by omega : d ≠ 0),
      form_eval_zero_of_degree_pos G (by omega), zero_pow (by omega : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, mul_zero, sub_zero, zero_sub, even_two.neg_pow, one_pow,
      mul_one, zero_add]
    unfold sphereTransferNormBudget
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : 0 ≤ (4 * (n : ℝ)) ^ d := by positivity
    nlinarith [sq_nonneg (4 * (n : ℝ))]
  · obtain ⟨ρ, hρ, u, hu, hxeq⟩ := exists_positive_radial_representation hxzero
    have hu' : ∑ i, u i ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu
    have hρsum : ρ ^ 2 = ∑ i, x i ^ 2 := by
      rw [hxeq]
      simp only [mul_pow, ← Finset.mul_sum, hu', mul_one]
    have hρbound : ρ ^ 2 ≤ 4 * (n : ℝ) := by
      rw [hρsum]
      calc
        ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, (4 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := (ScaledHypercube_mem_iff 2 x).mp hx i
          nlinarith [hi.1, hi.2]
        _ = 4 * (n : ℝ) := by simp; ring
    have hpower : ρ ^ (2 * d) ≤ (4 * (n : ℝ)) ^ d := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg ρ) hρbound d
    have hgap : G.eval u - spherePolyMin G.toMvPolynomial ≤ 2 := by
      have hG := (abs_le.mp (hunit u hu)).2
      have hmin := (abs_le.mp (abs_spherePolyMin_le_one G hn hunit)).1
      linarith
    have hfirst : ρ ^ (2 * d) * (G.eval u - spherePolyMin G.toMvPolynomial) ≤
        2 * (4 * (n : ℝ)) ^ d := by
      calc
        _ ≤ ρ ^ (2 * d) * 2 := mul_le_mul_of_nonneg_left hgap (pow_nonneg hρ.le _)
        _ ≤ 2 * (4 * (n : ℝ)) ^ d := by linarith
    have hsq : (ρ ^ 2 - 1) ^ 2 ≤ (4 * (n : ℝ) + 1) ^ 2 := by
      have habs : |ρ ^ 2 - 1| ≤ 4 * (n : ℝ) + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ρ]
      nlinarith [sq_abs (ρ ^ 2 - 1), abs_nonneg (ρ ^ 2 - 1)]
    rw [hxeq, eval_spherePenalty_radial G ρ hu]
    have hsecond := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (d : ℝ))
    unfold sphereTransferNormBudget
    linarith

/-- The norm budget contains no minimizer, conditioning parameter, or coefficient of `G`. -/
theorem sphereCubePolynomial_supNorm_le {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1) :
    polySupNorm (sphereCubePolynomial G) ≤ sphereTransferNormBudget n d := by
  apply polySupNorm_le_of_bound
  intro x hx
  rw [sphereCubePolynomial, polyScale_eval]
  apply spherePenalty_abs_eval_le_budget G hn hd hunit
  rw [ScaledHypercube_mem_iff]
  intro i
  have hi := (Hypercube_mem_iff x).mp hx i
  constructor <;> linarith [hi.1, hi.2]

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
