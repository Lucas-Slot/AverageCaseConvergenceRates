import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuadraticSquareCoefficients

/-! A choice of two cubic representatives modulo the monic quartic. Multiplying
the four cubics by a linear quaternion preserves divisibility of their sum of
squares and prevents the leading row from vanishing at a fourfold root. -/

noncomputable section

open Polynomial Set
open scoped Quaternion
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

def quarterTurn {A : Type*} [Neg A] (v : Fin 4 → A) : Fin 4 → A := ![-v 1,v 0,-v 3,v 2]

section Field
variable {K : Type*} [Field K]

theorem quarterTurn_dot_self (v : Fin 4 → K) : quarterTurn v ⬝ᵥ v = 0 := by
  simp [quarterTurn,dotProduct,Fin.sum_univ_four]
  ring

theorem quarterTurn_dot_turn (v : Fin 4 → K) : quarterTurn v ⬝ᵥ quarterTurn v = v ⬝ᵥ v := by
  simp [quarterTurn,dotProduct,Fin.sum_univ_four]
  ring

def turnRows (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  let t := quarterTurn (r 3)
  ![r 0-p 0 • t,r 1+quarterTurn (r 0)-p 1 • t,r 2+quarterTurn (r 1)-p 2 • t,
    r 3+quarterTurn (r 2)-p 3 • t]

private def polyRows (r : Fin 4 → Fin 4 → K) (i : Fin 4) := cubic (fun k ↦ r k i)

private theorem normSq_rows (r : Fin 4 → Fin 4 → K) :
    Quaternion.normSq (cubicVector r) = polyRows r ⬝ᵥ polyRows r := by
  rw [Quaternion.normSq_def',dotProduct,Fin.sum_univ_four]
  simp only [pow_two]
  rfl

private theorem turnRows_poly (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) :
    polyRows (turnRows p r) = (polyRows r + (X : K[X]) • quarterTurn (polyRows r)) -
      quartic p • (fun i ↦ C (quarterTurn (r 3) i)) := by
  ext1 i
  fin_cases i <;> simp [turnRows,quarterTurn,Matrix.vecHead,Matrix.vecTail,polyRows,cubic,quartic] <;> ring

private theorem linear_turn_norm (v : Fin 4 → K[X]) :
    (v+(X : K[X]) • quarterTurn v) ⬝ᵥ (v+(X : K[X]) • quarterTurn v) = (1+X^2)*(v ⬝ᵥ v) := by
  simp [quarterTurn,dotProduct,Fin.sum_univ_four]
  ring

/-- Polynomial reduction after the linear quaternion multiplication preserves
divisibility even if the quartic has multiple roots. -/
theorem quartic_dvd_turnRows {p : Fin 4 → K} {r : Fin 4 → Fin 4 → K}
    (hd : quartic p ∣ Quaternion.normSq (cubicVector r)) :
    quartic p ∣ Quaternion.normSq (cubicVector (turnRows p r)) := by
  rw [normSq_rows] at hd ⊢
  let v := polyRows r + (X : K[X]) • quarterTurn (polyRows r)
  let t (i : Fin 4) := C (quarterTurn (r 3) i)
  have he : (v-quartic p • t) ⬝ᵥ (v-quartic p • t) - v ⬝ᵥ v =
      quartic p*(quartic p*(t ⬝ᵥ t)-2*(v ⬝ᵥ t)) := by
    simp [dotProduct,Fin.sum_univ_four]
    ring
  have hh : quartic p ∣ v ⬝ᵥ v := by
    rw [show v ⬝ᵥ v = _ from linear_turn_norm (polyRows r)]
    exact dvd_mul_of_dvd_right hd _
  rw [turnRows_poly]
  exact (dvd_sub_left hh).mp ⟨_,he⟩

end Field

def chosenRows {K : Type*} [Field K] (rotate : Bool) (p : Fin 4 → K) (r : Fin 4 → Fin 4 → K) :=
  if rotate then turnRows p r else r

theorem quartic_dvd_chosenRows {K : Type*} [Field K] (e : Bool) {p : Fin 4 → K}
    {r : Fin 4 → Fin 4 → K} (h : quartic p ∣ Quaternion.normSq (cubicVector r)) :
    quartic p ∣ Quaternion.normSq (cubicVector (chosenRows e p r)) := by
  cases e
  · exact h
  · exact quartic_dvd_turnRows h

theorem analytic_chosenRows (e : Bool) (v : Coefficients) :
    AnalyticAt ℂ (fun z : Coefficients ↦ chosenRows e z.1 z.2) v := by
  cases e
  · exact (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin 4 → Fin 4 → ℂ)).analyticAt v
  · have h₁ (k : Fin 4) : AnalyticAt ℂ (fun z : Coefficients ↦ z.1 k) v :=
      analyticAt_pi_iff.mp ((ContinuousLinearMap.fst ℂ _ _).analyticAt v) k
    have h₂ (k : Fin 4) : AnalyticAt ℂ (fun z : Coefficients ↦ z.2 k) v :=
      analyticAt_pi_iff.mp ((ContinuousLinearMap.snd ℂ _ _).analyticAt v) k
    have ht (k : Fin 4) : AnalyticAt ℂ (fun z : Coefficients ↦ quarterTurn (z.2 k)) v := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact (analyticAt_pi_iff.mp (h₂ k) 1).neg
      · exact analyticAt_pi_iff.mp (h₂ k) 0
      · exact (analyticAt_pi_iff.mp (h₂ k) 3).neg
      · exact analyticAt_pi_iff.mp (h₂ k) 2
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k
    · exact (h₂ 0).sub ((h₁ 0).smul (ht 3))
    · exact ((h₂ 1).add (ht 0)).sub ((h₁ 1).smul (ht 3))
    · exact ((h₂ 2).add (ht 1)).sub ((h₁ 2).smul (ht 3))
    · exact ((h₂ 3).add (ht 2)).sub ((h₁ 3).smul (ht 3))

theorem fixed_chosenRows (e : Bool) (p : Fin 4 → ℂ) (r : Fin 4 → Fin 4 → ℂ)
    (hp : ∀ i, star (p i)=p i) (hr : ∀ k i, star (r k i)=r k i) (k i : Fin 4) :
    star (chosenRows e p r k i)=chosenRows e p r k i := by
  cases e
  · exact hr k i
  · fin_cases k <;> fin_cases i <;> simp [chosenRows,turnRows,quarterTurn,Matrix.vecHead,Matrix.vecTail,hp,hr]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
