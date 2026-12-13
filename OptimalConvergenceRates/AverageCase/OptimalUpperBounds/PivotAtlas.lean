import OptimalConvergenceRates.AverageCase.Kostlan.PermutedForms
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveCaps
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates

/-! Each member of the finite pivot atlas is the standard projective chart of a
Kostlan coordinate permutation. The formula covers both signs of the pivot. -/

noncomputable section

open Set Metric Complex Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def pivotPermutation {n : ℕ} (j : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' j).symm

@[simp] theorem pivotPermutation_last {n : ℕ} (j : Fin (n+1)) :
    pivotPermutation j (Fin.last n) = j := by simp [pivotPermutation]

@[simp] theorem pivotPermutation_castSucc {n : ℕ} (j : Fin (n+1)) (i : Fin n) :
    pivotPermutation j i.castSucc = j.succAbove i := by
  simp [pivotPermutation,finSuccEquiv'_below (Fin.castSucc_lt_last i)]

theorem permuted_sphere_mem {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin n → ℝ)
    (hx : x ∈ sphereSet n) : x ∘ e ∈ sphereSet n := by
  simp only [sphereSet,sphereQuadratic,Set.mem_ofPred_eq,map_sum,map_pow,eval_X] at hx ⊢
  exact (Equiv.sum_comp e (fun i ↦ x i^2)).trans hx

theorem spherePolyMin_permuted {n D : ℕ} (hn : 0 < n) (e : Equiv.Perm (Fin n)) (G : Form n D) :
    spherePolyMin (permutedForm e G).toMvPolynomial = spherePolyMin G.toMvPolynomial := by
  obtain ⟨x,hx,hxm⟩ := spherePolyMin_mem hn G.toMvPolynomial
  obtain ⟨y,hy,hym⟩ := spherePolyMin_mem hn (permutedForm e G).toMvPolynomial
  apply le_antisymm
  · have H := spherePolyMin_le_eval (permutedForm e G).toMvPolynomial _ (permuted_sphere_mem e x hx)
    change _ ≤ (permutedForm e G).eval (x ∘ e) at H
    rw [eval_permutedForm] at H
    have he : (x ∘ e) ∘ e.symm = x := by ext i; simp
    rw [he] at H
    exact H.trans_eq hxm
  · have H := spherePolyMin_le_eval G.toMvPolynomial _ (permuted_sphere_mem e.symm y hy)
    change _ ≤ G.eval (y ∘ e.symm) at H
    rw [← eval_permutedForm] at H
    exact H.trans_eq hym

theorem affineProjectiveValue_lift {n d : ℕ} (G : Form (n+1) (2*d)) (y : Fin n → ℝ) :
    affineProjectiveValue G y = G.eval (chartLift y)/(1+∑ i, y i^2)^d := by
  rw [affineProjectiveValue_sum,Form.eval_eq_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp [chartLift]

theorem pivot_chart_sphere_value {n d : ℕ} (G : Form (n+1) (2*d)) (j : Fin (n+1))
    (x : sphereSet (n+1)) (hj : x.val j ≠ 0) :
    affineProjectiveValue (permutedForm (pivotPermutation j) G) (pivotRatio j x.val) = G.eval x.val := by
  let e := pivotPermutation j
  let y := pivotRatio j x.val
  let t := x.val j
  let P := permutedForm e G
  have he : x.val ∘ e = fun i ↦ t*chartLift y i := by
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [e,t,chartLift]
    · simp [e,y,t,pivotRatio,chartLift]
      field_simp
  have hnorm : ∑ i, ((x.val ∘ e) i)^2 = 1 := by
    simpa only [sphereSet,sphereQuadratic,Set.mem_ofPred_eq,map_sum,map_pow,eval_X]
      using permuted_sphere_mem e x.val x.property
  have hden : 0 < 1+∑ i, y i^2 := by positivity
  have hpow : t^2*(1+∑ i, y i^2) = 1 := by
    rw [he] at hnorm
    simp only [mul_pow,← mul_sum,Fin.sum_univ_castSucc,chartLift,Fin.lastCases_castSucc,Fin.lastCases_last] at hnorm
    simpa only [one_pow,add_comm] using hnorm
  have hev : G.eval x.val = t^(2*d)*P.eval (chartLift y) := by
    have H := eval_permutedForm e G (x.val ∘ e)
    simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at H
    rw [← H,he]
    exact eval_scaled_argument P.toMvPolynomial_isHomogeneous _ t
  change affineProjectiveValue P y = _
  rw [affineProjectiveValue_lift,hev,div_eq_iff (pow_ne_zero d hden.ne'),pow_mul]
  calc _ = P.eval (chartLift y)*(t^2*(1+∑ i, y i^2))^d := by rw [hpow,one_pow,mul_one]
       _ = _ := by rw [mul_pow]; ring

/-- The projective cap identity uses the same global minimum as the original
sphere objective, including on the negative sheet. -/
theorem pivot_centered_value {n d : ℕ} (G : Form (n+1) (2*d)) (j : Fin (n+1))
    (x : sphereSet (n+1)) (hj : x.val j ≠ 0) :
    centeredChart (permutedForm (pivotPermutation j) G) (fun i ↦ (pivotRatio j x.val i:ℂ)) =
      ((G.eval x.val - spherePolyMin G.toMvPolynomial : ℝ):ℂ) := by
  rw [centeredChart,projectiveValue_ofReal,pivot_chart_sphere_value G j x hj,
    spherePolyMin_permuted (Nat.zero_lt_succ n),Complex.ofReal_sub]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
