import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.IntervalMatrixSOS
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GramCompression

/-! Simultaneous compression and real-axis bounds for the interval Gram factors. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem bounded_interval_matrix_sos (d : ℕ) (a b c : ℝ[X]) (da : a.natDegree ≤ 2*d)
    (db : b.natDegree ≤ 2*d) (dc : c.natDegree ≤ 2*d)
    (ha : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ a.eval x) (hc : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ c.eval x)
    (hdet : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ a.eval x*c.eval x-(b.eval x)^2) :
    ∃ r : ℕ, r ≤ 4*(d+1) ∧ ∃ P Q R S : Fin r → ℝ[X],
      a = (∑ i, (P i)^2)+(1-X^2)*∑ i, (Q i)^2 ∧
      b = (∑ i, P i*R i)+(1-X^2)*∑ i, Q i*S i ∧
      c = (∑ i, (R i)^2)+(1-X^2)*∑ i, (S i)^2 ∧
      ∀ i, (P i).natDegree ≤ d ∧ (R i).natDegree ≤ d ∧
        (Q i).natDegree ≤ d-1 ∧ (S i).natDegree ≤ d-1 := by
  obtain ⟨m,P,Q,R,S,h₁,h₂,h₃,hdeg⟩ := interval_matrix_sos d a b c da db dc ha hc hdet
  let V : Fin 4 → Fin m → ℝ[X] := ![P,Q,R,S]
  let deg : Fin 4 → ℕ := ![d,d-1,d,d-1]
  have hD (j : Fin 4) (i : Fin m) : (V j i).natDegree ≤ deg j := by
    fin_cases j
    · exact (hdeg i).1
    · exact (hdeg i).2.2.1
    · exact (hdeg i).2.1
    · exact (hdeg i).2.2.2
  obtain ⟨r, hr, W, dW, hW⟩ := compress_polynomial_rows deg V hD
  have hsq (j : Fin 4) : ∑ i, (W j i)^2 = ∑ i, (V j i)^2 := by simpa [sq] using hW j j
  refine ⟨r,?_,W 0,W 1,W 2,W 3,?_,?_,?_,fun i ↦ ⟨dW 0 i,dW 2 i,dW 1 i,dW 3 i⟩⟩
  · have H : ∑ j : Fin 4, (deg j+1) ≤ ∑ _j : Fin 4, (d+1) := by
      apply sum_le_sum
      intro j _
      fin_cases j <;> simp [deg]
    simpa [Nat.mul_comm] using hr.trans H
  · rw [hsq 0, hsq 1]; exact h₁
  · rw [hW 0 2, hW 1 3]; exact h₂
  · rw [hsq 2, hsq 3]; exact h₃

/-- The diagonal identity bounds the Euclidean norms of the rows uniformly on a
smaller interval. The constants are independent of their number. -/
theorem interval_square_bounds {r : ℕ} {a : ℝ[X]} {P Q : Fin r → ℝ[X]}
    (h : a = (∑ i, (P i)^2)+(1-X^2)*∑ i, (Q i)^2)
    {x : ℝ} (hx : |x| ≤ 1/2) :
    (∑ i, ((P i).eval x)^2) ≤ a.eval x ∧ (∑ i, ((Q i).eval x)^2) ≤ 2*a.eval x := by
  have h' := congrArg (fun p : ℝ[X] ↦ p.eval x) h
  simp only [eval_add,eval_finsetSum,eval_pow,eval_mul,eval_sub,eval_X,eval_one] at h'
  have h₁ := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin r) _ ↦ sq_nonneg ((P i).eval x))
  have h₂ := Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin r) _ ↦ sq_nonneg ((Q i).eval x))
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hweight : 0 ≤ 1-x^2-1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ x+1/2)]
  constructor <;> nlinarith [mul_nonneg hweight h₂]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
