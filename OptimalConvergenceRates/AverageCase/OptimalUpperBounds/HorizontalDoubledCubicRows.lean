import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalFiniteCubicSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSquareStability

/-! Adjoining the remainders of `X*Rᵢ` to those of `Rᵢ` preserves quartic
divisibility and gives a nonvanishing leading row at the fourfold-root model. -/

noncomputable section

open Set Metric Polynomial Finset
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

variable {ι K : Type*} [Fintype ι] [Field K]

def shiftedCubicRows (p : Fin 4 → K) (r : Fin 4 → ι → K) (k : Fin 4) (i : ι) :=
  ![0,r 0 i,r 1 i,r 2 i] k-p k*r 3 i

def doubledCubicRows (p : Fin 4 → K) (r : Fin 4 → ι → K) (k : Fin 4) : ι ⊕ ι → K :=
  Sum.elim (r k) (shiftedCubicRows p r k)

theorem quartic_dvd_doubled_rows {p : Fin 4 → K} {r : Fin 4 → ι → K}
    (hd : quartic p ∣ cubicSquareSum r) : quartic p ∣ cubicSquareSum (doubledCubicRows p r) := by
  let R (i : ι) := cubic (fun k ↦ r k i)
  let T (i : ι) := cubic (fun k ↦ shiftedCubicRows p r k i)
  let P := quartic p
  have he (i : ι) : T i=X*R i-C (r 3 i)*P := by
    simp [T,R,P,shiftedCubicRows,cubic,quartic]
    ring
  have hh (i : ι) : (T i)^2 = X^2*(R i)^2+P*(C (r 3 i)^2*P-2*C (r 3 i)*X*R i) := by rw [he]; ring
  rw [cubicSquareSum,Fintype.sum_sum_type]
  change P ∣ cubicSquareSum r+∑ i, (T i)^2
  apply dvd_add hd
  simp only [hh,sum_add_distrib,←mul_sum]
  exact dvd_add (dvd_mul_of_dvd_right hd (X^2)) (dvd_mul_right P _)

def doubledData (z : FiniteCoefficients ι) : FiniteCoefficients (ι ⊕ ι) := (z.1,doubledCubicRows z.1 z.2)

theorem doubledData_analytic (z : FiniteCoefficients ι) : AnalyticAt ℂ (doubledData (ι := ι)) z := by
  apply ((ContinuousLinearMap.fst ℂ _ _).analyticAt z).prod
  apply analyticAt_pi_iff.mpr
  intro k
  apply analyticAt_pi_iff.mpr
  intro i
  cases i with
  | inl i => exact analyticAt_pi_iff.mp (input_row z k) i
  | inr i =>
    have h (j : Fin 4) := analyticAt_pi_iff.mp (input_row z j) i
    have hc (j : Fin 4) := input_coeff z j
    fin_cases k <;> simp only [doubledCubicRows,Sum.elim_inr,shiftedCubicRows,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.cons_val_fin_one]
    all_goals first | exact analyticAt_const.sub ((hc _).mul (h 3)) | exact (h _).sub ((hc _).mul (h 3))

theorem doubledData_fixed {z : FiniteCoefficients ι} (hp : ∀ k, conj (z.1 k)=z.1 k)
    (hr : ∀ k i, conj (z.2 k i)=z.2 k i) (k : Fin 4) (i : ι ⊕ ι) :
    conj ((doubledData z).2 k i)=(doubledData z).2 k i := by
  cases i with
  | inl i => exact hr k i
  | inr i => fin_cases k <;> simp [doubledData,doubledCubicRows,shiftedCubicRows,hp,hr]

private theorem doubled_dot (a b c d : ι → K) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c+b ⬝ᵥ d := by
  simp [dotProduct,Fintype.sum_sum_type]

/-- At the model the doubled leading row is the direct sum of the cubic
row and a real unit row. Its squared length is at least one, and the
quadratic cancellation defect is zero. -/
theorem doubled_model (v w : ι → ℝ) (hw : w ⬝ᵥ w=1) (hv : v ⬝ᵥ w=0) :
    let V : ι → ℂ := fun i ↦ (v i : ℂ)
    let W : ι → ℂ := fun i ↦ (w i : ℂ)
    let z := doubledData ((0,![0,0,W,V]) : FiniteCoefficients ι)
    1 ≤ ‖leading z.2‖ ∧ cancellationDefect z=0 := by
  intro V W z
  have hdot (v w : ι → ℝ) :
      (fun i ↦ (v i:ℂ)) ⬝ᵥ (fun i ↦ (w i:ℂ))=((v ⬝ᵥ w:ℝ):ℂ) := by
    simp [dotProduct]
  have h₃ : z.2 3=Sum.elim V W := by
    funext j
    cases j <;> simp [z,doubledData,doubledCubicRows,shiftedCubicRows]
  have h₂ : z.2 2=Sum.elim W 0 := by
    funext j
    cases j <;> simp [z,doubledData,doubledCubicRows,shiftedCubicRows]
  have h₁ : z.2 1=0 := by
    funext j
    cases j <;> simp [z,doubledData,doubledCubicRows,shiftedCubicRows]
  have hww : W ⬝ᵥ W=1 := by rw [hdot,hw]; norm_num
  have hvw : V ⬝ᵥ W=0 := by rw [hdot,hv]; norm_num
  constructor
  · rw [leading,h₃,doubled_dot,hww,hdot]
    have hn : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    rw [←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    linarith
  · simp [cancellationDefect,h₁,h₂,h₃,doubled_dot,hww,hvw,show z.1=0 from rfl]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
