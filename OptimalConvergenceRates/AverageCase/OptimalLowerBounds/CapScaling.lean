import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ChartDistance

/-! Quadratic squares on the unit ball after angular rescaling of the cap. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

theorem unitBall_radial {x : Fin 3 → ℝ} (hx : ∑ i, x i ^ 2 ≤ 1) :
    ∃ (s : ℝ) (u : Fin 3 → ℝ), s ∈ Set.Icc 0 1 ∧ ∑ i, u i ^ 2 = 1 ∧
      x = fun i ↦ s * u i := by
  let s := Real.sqrt (∑ i, x i ^ 2)
  have hnn : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs : s ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hnn
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by nlinarith
  by_cases hz : s = 0
  · refine ⟨0, ![1, 0, 0], by constructor <;> norm_num, by norm_num [Fin.sum_univ_three], ?_⟩
    funext i
    have hi := single_le_sum (f := fun i ↦ x i ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
    simp only [zero_mul]
    nlinarith
  · refine ⟨s, fun i ↦ x i / s, ⟨hs0, hs1⟩, ?_, ?_⟩
    · simp only [div_pow, ← sum_div, ← hs, div_self (pow_ne_zero 2 hz)]
    · funext i
      field_simp

def capScale (r : ℝ) (q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (r ^ 2)⁻¹ * eval₂ C (fun i ↦ C r * X i) q

theorem capScale_degree (r : ℝ) (q : MvPolynomial (Fin 3) ℝ) :
    (capScale r q).totalDegree ≤ q.totalDegree := by
  have hv (i : Fin 3) : (C r * X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    simpa using totalDegree_mul (C r) (X i : MvPolynomial (Fin 3) ℝ)
  have hh := QuarticConvergence.totalDegree_aeval_le_mul_general _ hv q
  apply (totalDegree_mul ..).trans
  simpa only [totalDegree_C, zero_add, one_mul, aeval_def, algebraMap_eq] using hh

theorem eval_capScale (r : ℝ) (q : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    eval x (capScale r q) = eval (fun i ↦ r * x i) q / r ^ 2 := by
  simp [capScale, ← eval_assoc, Function.comp_def, div_eq_inv_mul]

theorem eval_capScale_squares {m : ℕ} (r : ℝ) (q : Fin m → MvPolynomial (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    eval x (∑ j, capScale r (q j) ^ 2) =
      ‖(WithLp.toLp 2 (fun j ↦ eval (fun i ↦ r * x i) (q j)) : EuclideanSpace ℝ (Fin m))‖ ^ 2 / r ^ 4 := by
  simp only [map_sum, map_pow, eval_capScale, div_pow, ← sum_div, EuclideanSpace.real_norm_sq_eq]
  congr 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
