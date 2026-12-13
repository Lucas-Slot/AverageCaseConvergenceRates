import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryQuarticModels
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveQuarticClassification

/-! A strictly positive repeated-root binary quartic has fixed real triangular
coordinates in which it is the square of the circle quadratic. -/

noncomputable section

open Set Metric Polynomial Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_binary_quartic_models {q : Fin 5 → ℝ} (h₀ : 0 < q 0)
    (hp : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < binaryQuarticValue q (z 0) (z 1)) :
    Squarefree (binaryQuarticPolynomial q) ∨ ∃ b c : ℝ, 0 < c ∧
      ∀ x y, binaryQuarticValue q x y = q 0*((x+b*y)^2+(c*y)^2)^2 := by
  by_cases hs : Squarefree (binaryQuarticPolynomial q)
  · exact Or.inl hs
  have hn (x : ℝ) : 0 < (binaryQuarticPolynomial q).eval x := by
    rw [binaryQuarticPolynomial_eval]
    exact hp ![x,1] (fun h ↦ one_ne_zero (congrFun h 1))
  obtain ⟨a,b,c,ha,hc,H⟩ := positive_quartic_square_coordinates _
    (binaryQuarticPolynomial_degree h₀.ne') hn hs
  have eval (x : ℝ) : binaryQuarticValue q x 1 = a*((x+b)^2+c^2)^2 := by
    rw [← binaryQuarticPolynomial_eval,H]
  have hlead : q 0 = a := by
    have e₁ := eval (-2)
    have e₂ := eval (-1)
    have e₃ := eval 0
    have e₄ := eval 1
    have e₅ := eval 2
    unfold binaryQuarticValue at e₁ e₂ e₃ e₄ e₅
    linear_combination (e₁-4*e₂+6*e₃-4*e₄+e₅)/24
  refine Or.inr ⟨b,c,hc,fun x y ↦ ?_⟩
  by_cases hy : y = 0
  · rw [hy]
    simp only [binaryQuarticValue,mul_zero,zero_pow,OfNat.ofNat_ne_zero,add_zero,zero_add]
    ring
  calc binaryQuarticValue q x y = y^4*binaryQuarticValue q (x/y) 1 := by
         rw [← binaryQuarticValue_homogeneous,mul_one,show y*(x/y)=x by field_simp]
       _ = _ := by rw [eval,← hlead]; field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
