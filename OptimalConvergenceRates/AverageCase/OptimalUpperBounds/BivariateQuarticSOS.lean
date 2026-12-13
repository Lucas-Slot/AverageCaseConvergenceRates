import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TernaryQuarticSOS
import OptimalConvergenceRates.ScaledRobinson.HomogenizationCore

/-! Quadratic squares for a globally nonnegative affine bivariate quartic. -/

noncomputable section

open Finset MvPolynomial OptimalConvergenceRates.ScaledRobinson

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem homogeneous_homogenize2To3 {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hd : p.totalDegree ≤ d) : (homogenize2To3 d p).IsHomogeneous d := by
  rw [homogenize2To3_as_sum_support]
  apply IsHomogeneous.sum
  intro e he
  apply isHomogeneous_monomial
  have hh := (le_totalDegree he).trans hd
  have hs : e 0 + e 1 = e.degree := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp only [homExp2To3, map_add, Finsupp.degree_single, hs]
  exact Nat.add_sub_of_le hh

private theorem eval_dehomogenize (p : MvPolynomial (Fin 3) ℝ) (x y : ℝ) :
    eval ![x,y] (dehomogenize3To2 p) = eval ![x,y,1] p := by
  change eval ![x,y] (eval₂ C ![X 0,X 1,1] p) = _
  rw [← eval_assoc]
  apply congrArg (fun v ↦ eval v p)
  funext i
  fin_cases i <;> simp

/-- A nonnegative polynomial of degree at most four on the whole plane has at most
six quadratic square factors, including when its true degree is smaller than four. -/
theorem bivariate_quartic_sos {p : MvPolynomial (Fin 2) ℝ} (hd : p.totalDegree ≤ 4)
    (hp : ∀ x, 0 ≤ eval x p) :
    ∃ r : ℕ, r ≤ 6 ∧ ∃ q : Fin r → MvPolynomial (Fin 2) ℝ,
      (∀ i, (q i).totalDegree ≤ 2) ∧ p = ∑ i, (q i) ^ 2 := by
  let f := homogenize2To3 4 p
  have df : f.IsHomogeneous 4 := homogeneous_homogenize2To3 hd
  let S := {v : Fin 3 → ℝ | v 2 ≠ 0}
  have hS : Dense S := (dense_compl_singleton (0:ℝ)).preimage (isOpenMap_eval (2:Fin 3))
  have hpos : S ⊆ {v | 0 ≤ eval v f} := by
    intro v hv
    have hz : v 2 ≠ 0 := hv
    let x := v 0 / v 2
    let y := v 1 / v 2
    have he : v = fun j ↦ v 2 * ![x,y,1] j := by
      funext i
      fin_cases i <;> simp [x,y] <;> field_simp
    change 0 ≤ eval v f
    rw [he, Kostlan.eval_scaled_argument df, ← eval_dehomogenize]
    change 0 ≤ _ * eval _ (dehomogenize3To2 (homogenize2To3 4 p))
    rw [dehomogenize3To2_homogenize2To3]
    exact mul_nonneg (by positivity) (hp _)
  have hc : IsClosed {v | 0 ≤ eval v f} := isClosed_le continuous_const (continuous_eval f)
  obtain ⟨r, hr, u, du, hu⟩ := ternary_quartic_sos df (fun v ↦ closure_minimal hpos hc (hS v))
  refine ⟨r,hr,fun i ↦ dehomogenize3To2 (u i),
    fun i ↦ (dehomogenize3To2_totalDegree_le _).trans (du i).totalDegree_le,?_⟩
  have h := congrArg dehomogenize3To2 hu
  simpa only [f, dehomogenize3To2_homogenize2To3, map_sum, map_pow] using h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
