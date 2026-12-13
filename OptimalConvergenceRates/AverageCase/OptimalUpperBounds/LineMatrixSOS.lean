import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinarySOS
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GramCancellation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealPolynomialGram

/-! Polynomial Gram factorization of positive semidefinite two-by-two matrices on the real line. -/

noncomputable section

open Finset Polynomial
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open PolynomialGram

/-- A positive semidefinite two-by-two real polynomial matrix is a real polynomial
Gram matrix. Each column has degree bounded by half the degree of its diagonal entry. -/
theorem line_matrix_sos (a b c : ℝ[X]) (ha : ∀ t, 0 ≤ a.eval t) (hc : ∀ t, 0 ≤ c.eval t)
    (hd : ∀ t, 0 ≤ (a*c-b^2).eval t) : ∃ r : ℕ, ∃ u v : Fin r → ℝ[X],
    a = ∑ i, (u i)^2 ∧ b = ∑ i, u i*v i ∧ c = ∑ i, (v i)^2 ∧
    (∀ i, 2*(u i).natDegree ≤ a.natDegree) ∧ (∀ i, 2*(v i).natDegree ≤ c.natDegree) := by
  classical
  by_cases h0 : a = 0
  · have hb : b = 0 := by
      apply Polynomial.funext
      intro t
      have hh := hd t
      simp only [h0, zero_mul, zero_sub, eval_neg, eval_pow, eval_zero] at *
      nlinarith [sq_nonneg (b.eval t)]
    obtain ⟨v,w,he,hv,hw⟩ := univariate_two_squares hc
    refine ⟨2,fun _ ↦ 0,![v,w],?_,?_,?_,?_,?_⟩
    · simp [h0]
    · simp [hb]
    · simpa [Fin.sum_univ_two] using he
    · simp
    · intro i
      fin_cases i <;> assumption
  obtain ⟨p,q,hpq,_,_⟩ := univariate_two_squares hd
  obtain ⟨u,v,huv,_,_⟩ := univariate_two_squares ha
  obtain ⟨A,hA⟩ := complex_norm_of_two_squares huv
  let f (z : ℝ[X]) := z.map Complex.ofRealHom
  have hf (z : ℝ[X]) : (f z).map (starRingEnd ℂ) = f z := by ext j; simp [f]
  have hA₀ : A ≠ 0 := by
    intro he
    apply h0
    simpa [he] using hA.symm
  let M : Fin 2 → Fin 2 → ℝ[X] := ![![a,b],![b,c]]
  let V : Fin 2 → Column (Fin 3) := ![![f a,0,0],![f b,f p,f q]]
  have hdet : f a * f c - f b^2 = f p^2 + f q^2 := by
    have he := congrArg f hpq
    simpa [f] using he
  have hinit (j k : Fin 2) : gram (V j) (V k) = (A.map (starRingEnd ℂ)*A)*f (M j k) := by
    rw [hA]
    change _ = f a * _
    fin_cases j <;> fin_cases k <;> simp [V,M,gram,Fin.sum_univ_three,hf,pow_two] <;> first | solve | ring | linear_combination -hdet
  obtain ⟨r,U,hU⟩ := cancel_polynomial_norm A hA₀ (fun j k ↦ f (M j k)) V hinit
  let U₀ := realColumn (U 0)
  let U₁ := realColumn (U 1)
  have he₀ : a = ∑ i, U₀ i^2 := by simpa [M,U₀,pow_two] using (realColumn_gram (hU 0 0)).symm
  have he₁ : b = ∑ i, U₀ i*U₁ i := by simpa [M,U₀,U₁] using (realColumn_gram (hU 0 1)).symm
  have he₂ : c = ∑ i, U₁ i^2 := by simpa [M,U₁,pow_two] using (realColumn_gram (hU 1 1)).symm
  exact ⟨r+r,U₀,U₁,he₀,he₁,he₂,fun i ↦ he₀ ▸ sum_sq_natDegree_leading_bound U₀ i,
    fun i ↦ he₂ ▸ sum_sq_natDegree_leading_bound U₁ i⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
