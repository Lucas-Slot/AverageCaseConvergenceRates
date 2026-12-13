import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RescaledFamily
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.AffineProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The rescaled family converges to the separated affine profile on the three-dimensional cap. -/

noncomputable section

open MvPolynomial Finset Metric
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers

def poleCircle (h : ℕ) (u : Fin 3 → ℝ) (t : ℝ) : Fin (4+h) → ℝ :=
  Fin.append (Fin.cons (Real.cos t) (fun i ↦ Real.sin t * u i)) (fun _ ↦ 0)

theorem poleCircle_mem {h : ℕ} {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) (t : ℝ) :
    poleCircle h u t ∈ sphereSet (4+h) := by
  have hEval (v : Fin (4+h) → ℝ) : eval v (sphereQuadratic _) = ∑ i, v i^2 := by
    simp [sphereQuadratic]
  change eval _ (sphereQuadratic _) = 1
  rw [hEval, Fin.sum_univ_add]
  simp only [poleCircle,
    Fin.append_left, Fin.append_right, zero_pow (by decide : 2 ≠ 0), sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.mul_sum, hu, mul_one]
  exact Real.cos_sq_add_sin_sq _

theorem weight_poleCircle {h : ℕ} (r : ℝ) {u : Fin 3 → ℝ} (hu : ∑ i, u i ^ 2 = 1) (t : ℝ) :
    perturbationWeight r (poleCircle h u t) = r^4 + Real.sin t^4 := by
  simp [perturbationWeight, normalSq, softSq, poleCircle, mul_pow, ← Finset.mul_sum, hu]
  <;> ring

/-- Value after removing the fourth power of the radius in angular coordinates. -/
def profileValue (c : ℝ) (z : ℝ × ℝ × (Fin 3 → ℝ)) : ℝ :=
  eval (Fin.cons (Real.cos z.1) (fun i ↦ z.2.1 * Real.sinc z.1 * z.2.2 i)) (positiveQuartic c)

private theorem continuous_profileValue (c : ℝ) : Continuous (profileValue c) := by
  apply (continuous_eval _).comp
  apply continuous_pi
  exact Fin.cases (by simpa [Function.comp_def] using Real.continuous_cos.comp continuous_fst)
    (fun j ↦ by simp only [Fin.cons_succ]; fun_prop)

theorem rescaledFamily_poleCircle_exact {h d : ℕ} (c r s : ℝ) (u : Fin 3 → ℝ)
    (hu : ∑ i, u i ^ 2 = 1) :
    eval (poleCircle h u (r*s)) (rescaledFamily h d c r) =
      r^4 * profileValue c (r*s,s,u) := by
  rw [eval_rescaledFamily_sphere _ _ _ (poleCircle_mem hu _)]
  have hn : normalSq (poleCircle h u (r*s)) = 0 := by simp [normalSq, poleCircle]
  rw [hn, add_zero, profileValue, ← Kostlan.eval_scaled_argument (positiveQuartic_isHomogeneous c)]
  apply congrArg (fun y ↦ eval y (positiveQuartic c))
  funext i
  refine Fin.cases (by simp [poleCircle]) (fun j ↦ ?_) i
  simp only [poleCircle, Fin.append_left, Fin.cons_succ]
  have hs : r*s*Real.sinc (r*s) = Real.sin (r*s) := by
    by_cases hz : r*s = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz, mul_comm (r*s), div_mul_cancel₀ _ hz]
  rw [← hs]
  ring

/-- Uniform persistence of the affine profile under angular rescaling, with
all radial segments of the real unit ball controlled by the same radius. -/
theorem rescaledFamily_poleCircle_limit (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {h d : ℕ} {r s : ℝ}, 0 < r → r ≤ r₀ →
      s ∈ Set.Icc (0:ℝ) 1 → ∀ u : Fin 3 → ℝ, ∑ i, u i^2 = 1 →
      |eval (poleCircle h u (r*s)) (rescaledFamily h d c r) / r^4 -
        eval (fun i ↦ s*u i) (affineProfile c)| ≤ η := by
  let K := closedBall (0 : ℝ × ℝ × (Fin 3 → ℝ)) 1
  have hc : UniformContinuousOn (profileValue c) K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (continuous_profileValue c).continuousOn
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hc η hη
  refine ⟨min 1 (δ/2), lt_min zero_lt_one (half_pos hδ), ?_⟩
  intro h d r s hr hr0 hs u hu
  have hθ : |r*s| ≤ r := by rw [abs_of_nonneg (mul_nonneg hr.le hs.1)]; nlinarith [hs.2]
  have hu' : ‖u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hh := single_le_sum (f := fun i ↦ u i^2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
    rw [hu] at hh
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hK (v : ℝ) (hv : |v| ≤ 1) : (v,s,u) ∈ K := by
    simpa [K, mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hs.1]
      using And.intro hv (And.intro hs.2 hu')
  have he := hsmall (r*s,s,u) (hK (r*s) (hθ.trans (hr0.trans (min_le_left ..))))
    (0,s,u) (hK 0 (by norm_num)) (by
      simpa [Prod.dist_eq, Real.dist_eq, hδ] using hθ.trans_lt
        ((hr0.trans (min_le_right 1 (δ/2))).trans_lt (half_lt_self hδ)))
  rw [rescaledFamily_poleCircle_exact _ _ _ _ hu, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne'),
    eval_affineProfile]
  simpa [Real.dist_eq, profileValue] using he.le

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
