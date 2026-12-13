import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagTaylorTransport
import Mathlib.Data.Fin.Tuple.Basic

/-! Transforming the true tensor components to an arbitrary sampled frame by multilinearity. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem basis_tensor_expansion {n k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin n → ℝ) ℝ)
    (v : Fin k → Fin n → ℝ) :
    T v = ∑ s : Fin k → Fin n, T (fun j ↦ Pi.single (s j) 1) * ∏ j, v j (s j) := by
  let g (j : Fin k) (i : Fin n) : Fin n → ℝ := v j i • Pi.single i 1
  have he (j) : v j = ∑ i, g j i := by
    ext i
    simp [g,Finset.sum_apply,Pi.single_apply]
  have H := T.toMultilinearMap.map_sum g
  change T (fun j ↦ ∑ i, g j i) = ∑ s : Fin k → Fin n, T (fun j ↦ g j (s j)) at H
  calc T v = T (fun j ↦ ∑ i, g j i) := congrArg T (funext he)
       _ = _ := H.trans (sum_congr rfl fun s _ ↦ by
         have hh := T.map_smul_univ (fun j ↦ v j (s j)) (fun j ↦ Pi.single (s j) (1:ℝ))
         simpa [g,smul_eq_mul,mul_comm] using hh)

private theorem sum_axis_tuples {n k : ℕ} (g : (Fin (k+1) → Fin n) → ℝ) :
    ∑ s, g s = ∑ i, ∑ t : Fin k → Fin n, g (Fin.cons i t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) ↦ Fin n)).sum_comp g,Fintype.sum_prod_type]
  rfl

/-- The sums in the weighted frame estimate are the contractions of the
unchanged physical gradient, Hessian, and cubic against the sampled columns. -/
theorem tensor_frame_expansions {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (K : Fin n → Fin n → ℝ) :
    (∀ p, iteratedFDeriv ℝ 1 f x (fun _ ↦ fun i ↦ K i p) =
      ∑ i, tensorComponent f (firstAxis i) x * K i p) ∧
    (∀ p q, iteratedFDeriv ℝ 2 f x (Fin.cons (fun i ↦ K i q) (fun _ ↦ fun i ↦ K i p)) =
      ∑ i, ∑ j, tensorComponent f (secondAxes i j) x * K i p * K j q) ∧
    (∀ p q s, iteratedFDeriv ℝ 3 f x
        (Fin.cons (fun i ↦ K i s) (Fin.cons (fun i ↦ K i q) (fun _ ↦ fun i ↦ K i p))) =
      ∑ i, ∑ j, ∑ k, tensorComponent f (thirdAxes i j k) x * K i p * K j q * K k s) := by
  have e1 (i : Fin n) (t : Fin 0 → Fin n) : Fin.cons i t = firstAxis i := by
    funext j
    fin_cases j
    rfl
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [basis_tensor_expansion,sum_axis_tuples]
    simp [e1,firstAxis,tensorComponent]
  · intro p q
    rw [basis_tensor_expansion,sum_axis_tuples,sum_comm]
    simp_rw [sum_axis_tuples (k := 0)]
    simp [e1,Fin.prod_univ_succ,tensorComponent,secondAxes,firstAxis,mul_assoc,mul_comm,mul_left_comm]
  · intro p q s
    rw [basis_tensor_expansion,sum_axis_tuples]
    simp_rw [sum_axis_tuples (k := 1),sum_axis_tuples (k := 0)]
    simp only [Fintype.sum_unique,e1,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Finset.univ_eq_empty,prod_empty,mul_one]
    conv_lhs =>
      arg 2
      intro k
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp [tensorComponent,thirdAxes,secondAxes,firstAxis,mul_assoc,mul_comm,mul_left_comm]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
