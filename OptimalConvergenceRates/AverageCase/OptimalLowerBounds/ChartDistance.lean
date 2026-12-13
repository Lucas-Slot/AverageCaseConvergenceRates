import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.AffineProfile
import OptimalConvergenceRates.QuarticConvergence.SchmudgenCube.ProductCircle
import Mathlib.Topology.ContinuousMap.Compact

/-! Uniform separation of the affine quartic from quadratic sums of squares on the unit ball. -/

noncomputable section

open MvPolynomial Finset Topology
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

private abbrev Cube := Set.Icc (fun _ : Fin 3 ↦ (-1/2 : ℝ)) (fun _ ↦ (1/2 : ℝ))

private def evaluateOnCube (v : ExpLE 3 4 → ℝ) : C(Cube, ℝ) :=
  ⟨fun x ↦ eval x.val (polyOfVec 4 v),
    (continuous_eval _).comp continuous_subtype_val⟩

private def cubeEvaluation : (ExpLE 3 4 → ℝ) →ₗ[ℝ] C(Cube, ℝ) where
  toFun := evaluateOnCube
  map_add' u v := by
    ext x
    simp [evaluateOnCube, polyOfVec, eval_monomial, add_mul, sum_add_distrib]
  map_smul' t v := by
    ext x
    simp [evaluateOnCube, polyOfVec, eval_monomial, Finset.mul_sum, mul_assoc]

private theorem cubeEvaluation_injective : Function.Injective cubeEvaluation := by
  intro u v huv
  have he : polyOfVec 4 u = polyOfVec 4 v := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.Icc (-1/2 : ℝ) (1/2))
      (fun _ ↦ Set.Icc_infinite (by norm_num))
    intro x hx
    have hc : x ∈ Cube :=
      ⟨fun i ↦ (hx i (Set.mem_univ i)).1, fun i ↦ (hx i (Set.mem_univ i)).2⟩
    exact congrArg (fun f : C(Cube, ℝ) ↦ f ⟨x, hc⟩) huv
  simpa using congrArg (coeffVec 4) he

private theorem affineProfile_degree (c : ℝ) : (affineProfile c).totalDegree ≤ 4 := by
  have hv : ∀ i : Fin 4, ((Fin.cons (α := fun _ ↦ MvPolynomial (Fin 3) ℝ) 1 X) i).totalDegree ≤ 1 :=
    Fin.cases (by simp) (fun _ ↦ by simp)
  have he := QuarticConvergence.totalDegree_aeval_le_mul_general _ hv (positiveQuartic c)
  exact (by simpa only [one_mul, affineProfile, aeval_def, algebraMap_eq] using he :
    (affineProfile c).totalDegree ≤
    (positiveQuartic c).totalDegree).trans (positiveQuartic_isHomogeneous c).totalDegree_le

/-- Some point in the Euclidean unit ball witnesses the same positive minimum
error for every quadratic SOS, independently of the number of roots. -/
theorem exists_affineProfile_separated :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ S : MvPolynomial (Fin 3) ℝ,
      Nonempty (DegreeBoundedSOS S 2) → ∃ x : Fin 3 → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧
        δ ≤ |eval x (affineProfile c) - eval x S| := by
  obtain ⟨c, d, hc, hd, hsep⟩ := exists_positiveQuartic_separated
  have hout : coeffVec 4 (affineProfile c) ∉ degreeBoundedSOSCoeffCone 3 2 := by
    rintro ⟨S, hS, he⟩
    have heq := eq_of_coeffVec_eq (totalDegree_le_of_nonempty_degreeBoundedSOS hS)
      (affineProfile_degree c) he
    subst S
    have hz := hsep _ (lift_affineProfile_sos hS.some)
    exact hd.not_ge (by simpa using hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_degreeBoundedSOSCoeffCone 3 2).isOpen_compl.mem_nhds hout)
  obtain ⟨K, hK, hanti⟩ := (LinearMap.injective_iff_antilipschitz cubeEvaluation).mp
    cubeEvaluation_injective
  let δ := ε / (2 * (K : ℝ))
  have hk : 0 < (K : ℝ) := hK
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨c, δ, hc, hδ, ?_⟩
  intro S hS
  by_contra! h
  let v := coeffVec 4 (affineProfile c)
  let u := coeffVec 4 S
  have hdist : dist (cubeEvaluation u) (cubeEvaluation v) ≤ δ := by
    rw [dist_eq_norm, ContinuousMap.norm_le _ hδ.le]
    intro x
    have hs (i : Fin 3) : x.val i ^ 2 ≤ 1/4 := by
      have hlo := x.property.1 i
      have hhi := x.property.2 i
      dsimp at hlo hhi
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
    have hb : ∑ i, x.val i ^ 2 ≤ 1 := by
      rw [Fin.sum_univ_three]
      linarith [hs 0, hs 1, hs 2]
    change ‖eval x.val (polyOfVec 4 u) - eval x.val (polyOfVec 4 v)‖ ≤ δ
    simpa only [Real.norm_eq_abs, u, v, polyOfVec_coeffVec (affineProfile_degree c),
      polyOfVec_coeffVec (totalDegree_le_of_nonempty_degreeBoundedSOS hS), abs_sub_comm] using
      (h x.val hb).le
  have hu : dist u v < ε := calc
    _ ≤ (K : ℝ) * dist (cubeEvaluation u) (cubeEvaluation v) := hanti.le_mul_dist u v
    _ ≤ K * δ := mul_le_mul_of_nonneg_left hdist hk.le
    _ < ε := by dsimp [δ]; field_simp; nlinarith
  exact (hball (Metric.mem_ball.mpr hu)) ⟨S, hS, rfl⟩

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
