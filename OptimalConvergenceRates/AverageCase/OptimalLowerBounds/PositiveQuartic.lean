import OptimalConvergenceRates.LowerDegreeBoundsSchmudgen.ChoiLam.ChoiLam
import OptimalConvergenceRates.BasicNotions.SphereSOS
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A coercive perturbation of Choi–Lam separated from the cone of quadratic squares. -/

noncomputable section

open MvPolynomial Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open OptimalConvergenceRates.SphereBallTransfers

/-- The profile used on the three flat coordinates after dehomogenizing at the pole. -/
def positiveQuartic (c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  choiLamQuartic + C c * sphereQuadratic 4 ^ 2

theorem quadratic_isHomogeneous (n : ℕ) : (sphereQuadratic n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ ↦ isHomogeneous_X_pow i 2)

theorem positiveQuartic_isHomogeneous (c : ℝ) : (positiveQuartic c).IsHomogeneous 4 := by
  have pair (i j : Fin 4) : (X i ^ 2 * X j ^ 2 : MvPolynomial _ ℝ).IsHomogeneous 4 :=
    (isHomogeneous_X_pow i 2).mul (isHomogeneous_X_pow j 2)
  have mixed : (4 * X 0 * X 1 * X 2 * X 3 : MvPolynomial (Fin 4) ℝ).IsHomogeneous 4 := by
    rw [show (4 : MvPolynomial (Fin 4) ℝ) = C 4 from (map_ofNat C 4).symm]
    exact ((((isHomogeneous_X ℝ 0).C_mul 4).mul (isHomogeneous_X ℝ 1)).mul
      (isHomogeneous_X ℝ 2)).mul (isHomogeneous_X ℝ 3)
  exact (((((isHomogeneous_X_pow 0 4).add (pair 1 2)).add (pair 2 3)).add
    (pair 3 1)).sub mixed).add (((quadratic_isHomogeneous 4).pow 2).C_mul c)

theorem positiveQuartic_coercive (c : ℝ) (x : Fin 4 → ℝ) :
    c * (∑ i, x i ^ 2) ^ 2 ≤ eval x (positiveQuartic c) := by
  simp only [positiveQuartic, sphereQuadratic, map_add, map_mul, map_pow, eval_C,
    map_sum, eval_X, le_add_iff_nonneg_left]
  exact choiLamQuartic_nonneg_global x

/-- One positive perturbation has an entire coefficient ball disjoint from the SOS cone. -/
theorem exists_positiveQuartic_separated :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ S : MvPolynomial (Fin 4) ℝ,
      Nonempty (DegreeBoundedSOS S 2) →
      δ ≤ dist (coeffVec 4 (positiveQuartic c)) (coeffVec 4 S) := by
  classical
  have hnot : coeffVec 4 choiLamQuartic ∉ degreeBoundedSOSCoeffCone 4 2 := by
    rintro ⟨S, hS, he⟩
    have hdeg := totalDegree_le_of_nonempty_degreeBoundedSOS hS
    have hEq : S = choiLamQuartic :=
      eq_of_coeffVec_eq (d := 4) hdeg choiLamQuartic_totalDegree_le_four he
    exact choiLamQuartic_not_sos (hEq ▸ hS.some.toIsSOS)
  have hcont : Continuous (fun c : ℝ ↦ coeffVec 4 (positiveQuartic c)) := by
    apply continuous_pi
    intro i
    change Continuous (fun c : ℝ ↦
      (choiLamQuartic + C c * sphereQuadratic 4 ^ 2).coeff i.1)
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hzero : coeffVec 4 (positiveQuartic 0) ∉ degreeBoundedSOSCoeffCone 4 2 := by
    simpa [positiveQuartic] using hnot
  have hev := ((isClosed_degreeBoundedSOSCoeffCone 4 2).isOpen_compl.preimage hcont).mem_nhds hzero
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hev
  have hc : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_degreeBoundedSOSCoeffCone 4 2).isOpen_compl.mem_nhds (hsub hc))
  refine ⟨ε / 2, δ, half_pos hε, hδ, ?_⟩
  intro S hS
  apply le_of_not_gt
  intro hlt
  exact (hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hlt))) ⟨S, hS, rfl⟩

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
