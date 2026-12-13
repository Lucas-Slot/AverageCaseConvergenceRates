import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.LocalizedTrigEstimate
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The two disk extensions for restrictions of multivariate polynomials to a great circle. -/

noncomputable section

open Complex MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

/-- Entire continuation of the restriction to the plane spanned by the two coordinate vectors. -/
def circleRestriction {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (a b : Fin n → ℂ) (t : ℂ) : ℂ :=
  eval (fun i ↦ a i * cos t + b i * sin t) p

private def circleNumerator (a b z : ℂ) : ℂ :=
  a * (z^2 + 1)/2 + b * ((1-z^2)*I)/2

private theorem circleNumerator_exp (a b t : ℂ) :
    circleNumerator a b (exp (t*I)) = exp (t*I) * (a*cos t + b*sin t) := by
  simp only [circleNumerator, cos, sin, neg_mul, exp_neg]
  field_simp [exp_ne_zero]
  <;> ring

theorem circleRestriction_differentiable {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (a b : Fin n → ℂ) :
    Differentiable ℂ (circleRestriction p a b) := by
  change Differentiable ℂ (fun t ↦ eval (fun i ↦ a i * cos t + b i * sin t) p)
  simp_rw [eval_eq']
  fun_prop

theorem circleRestriction_hasDiskExtension {n k : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (hp : p.totalDegree ≤ k) (a b : Fin n → ℂ) : HasDiskExtension k (circleRestriction p a b) := by
  classical
  let g (z : ℂ) := ∑ e ∈ p.support, p.coeff e * z ^ (k-e.degree) *
    ∏ i : Fin n, circleNumerator (a i) (b i) z ^ e i
  refine ⟨g, ?_, ?_⟩
  · dsimp [g, circleNumerator]
    fun_prop
  intro t
  rw [Complex.exp_nat_mul, smul_eq_mul, circleRestriction, eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hd : e.degree ≤ k := (le_totalDegree he).trans hp
  simp_rw [circleNumerator_exp, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  have hw := (pow_add (exp (t*I)) (k-e.degree) e.degree).symm
  rw [Nat.sub_add_cancel hd] at hw
  linear_combination p.coeff e * (∏ i : Fin n, (a i*cos t + b i*sin t)^e i) * hw

theorem circleRestriction_neg {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (a b : Fin n → ℂ) :
    (fun t ↦ circleRestriction p a b (-t)) = circleRestriction p a (-b) := by
  funext t
  simp [circleRestriction, mul_neg]

/-- Collect the roots before taking a norm to keep the estimate uniform in their number. -/
def circleVector {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ) (a b : Fin n → ℂ) (t : ℂ) :
    EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j ↦ circleRestriction (p j) a b t

private theorem circleVector_extension {n m k : ℕ} (p : Fin m → MvPolynomial (Fin n) ℂ)
    (hp : ∀ j, (p j).totalDegree ≤ k) (a b : Fin n → ℂ) :
    HasDiskExtension k (circleVector p a b) := by
  choose g hd hg using fun j ↦ circleRestriction_hasDiskExtension (p j) (hp j) a b
  refine ⟨fun z ↦ WithLp.toLp 2 (fun j ↦ g j z), differentiable_euclidean.mpr hd, ?_⟩
  intro t
  ext j
  exact hg j t

/-- Third derivative bound for an actual vector of degree-bounded polynomial roots. -/
theorem circleVector_localized_third_derivative {n m k : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℂ) (hp : ∀ j, (p j).totalDegree ≤ k)
    (a b : Fin n → ℂ) (hk : 2 ≤ k) {r A : ℝ} (hr : 0 < r) (hkr : (k:ℝ)*r ≤ 1) (hA : 0 ≤ A)
    (hb : ∀ t : ℝ, ‖circleVector p a b t‖ ≤ A*(r^2 + Real.sin t^2)) {t : ℝ} (ht : |t| ≤ r) :
    ‖iteratedDeriv 3 (circleVector p a b) (t:ℂ)‖ ≤ (750 * Real.exp 2)*A*k := by
  apply localized_third_derivative hk hr hkr hA _ (circleVector_extension p hp a b) _ hb ht
  · exact differentiable_euclidean.mpr fun j ↦ circleRestriction_differentiable (p j) a b
  · have he : (fun w ↦ circleVector p a b (-w)) = circleVector p a (-b) := by
      funext w
      ext j
      exact congrFun (circleRestriction_neg (p j) a b) w
    rw [he]
    exact circleVector_extension p hp a (-b)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
