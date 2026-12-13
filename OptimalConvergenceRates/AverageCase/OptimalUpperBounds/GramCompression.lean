import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Row bounds for Gram factors from the span of the column coefficient vectors. -/

noncomputable section

open Finset Polynomial
open scoped InnerProductSpace
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem compress_polynomial_rows {J : Type*} [Fintype J] {m : ℕ} (d : J → ℕ)
    (V : J → Fin m → ℝ[X]) (hV : ∀ j i, (V j i).natDegree ≤ d j) :
    ∃ r : ℕ, r ≤ ∑ j, (d j+1) ∧ ∃ W : J → Fin r → ℝ[X],
      (∀ j i, (W j i).natDegree ≤ d j) ∧
      ∀ j k, ∑ i, W j i * W k i = ∑ i, V j i * V k i := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let c (a : (j : J) × Fin (d j+1)) : E := WithLp.toLp 2 fun i ↦ (V a.1 i).coeff a.2
  let K := Submodule.span ℝ (Set.range c)
  let r := Module.finrank ℝ K
  let b := stdOrthonormalBasis ℝ K
  let v (j : J) (t : ℝ) : E := WithLp.toLp 2 fun i ↦ (V j i).eval t
  have hexp (j : J) (t : ℝ) : v j t = ∑ k : Fin (d j+1), t^k.val • c ⟨j,k⟩ := by
    ext i
    change (V j i).eval t = _
    rw [eval_eq_sum_range' (show (V j i).natDegree < d j+1 by have := hV j i; omega),
      ← Fin.sum_univ_eq_sum_range]
    simp [c, mul_comm, E]
  have hmem (j : J) (t : ℝ) : v j t ∈ K := by
    rw [hexp]
    exact K.sum_mem fun i _ ↦ K.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  let W (j : J) (k : Fin r) : ℝ[X] := ∑ i, C ((b k).val i)*V j i
  have hw (j : J) (k : Fin r) (t : ℝ) :
      (W j k).eval t = ⟪b k, (⟨v j t,hmem j t⟩ : K)⟫_ℝ := by
    change (∑ i, C ((b k).val i)*V j i).eval t = ⟪(b k).val,v j t⟫_ℝ
    simp [eval_finsetSum, PiLp.inner_apply, v, E]
    exact sum_congr rfl fun _ _ ↦ mul_comm ..
  refine ⟨r,?_,W,?_,?_⟩
  · have hdim := finrank_span_le_ncard (R := ℝ) (Set.range c) (Set.finite_range c)
    have hcard : (Set.range c).ncard ≤ Fintype.card ((j : J) × Fin (d j+1)) := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_image_le (f := c) (s := Set.univ)
    simpa [r,K, Fintype.card_sigma] using hdim.trans hcard
  · intro j i
    apply natDegree_sum_le_of_forall_le
    exact fun k _ ↦ (natDegree_C_mul_le ..).trans (hV j k)
  · intro j k
    apply Polynomial.funext
    intro t
    rw [eval_finsetSum,eval_finsetSum]
    simp only [eval_mul,hw]
    let x : K := ⟨v j t,hmem j t⟩
    let y : K := ⟨v k t,hmem k t⟩
    calc ∑ i, ⟪b i,x⟫_ℝ * ⟪b i,y⟫_ℝ = ⟪x,y⟫_ℝ := by
           conv_lhs => arg 2; intro i; lhs; rw [real_inner_comm]
           exact b.sum_inner_mul_inner x y
         _ = _ := by
           change ⟪v j t,v k t⟫_ℝ = _
           simp [v,PiLp.inner_apply,E]
           exact sum_congr rfl fun _ _ ↦ mul_comm ..

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
