import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LineMatrixSOS
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GramCompression

/-! The positive polynomial matrix of the true transverse profile. Its
two columns use at most eleven rows. The column extending the transverse
quadratic is affine, and the weak column has degree at most eight. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_physical_minor (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D B τ v G K A J : ℝ} (hD : 1 ≤ D) (hG : 0 ≤ G)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτv : τ ≤ v)
    (hDτ : 64*D^2*τ ≤ 1) (hK₀ : K^2*τ ≤ v) (hmargin : 2*(J*τ) ≤ v)
    (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    (hwin : TransverseMatrixWindows (vertexJetCoeff p) v D G K A τ) :
    let c := vertexJetCoeff p
    let H := transverseGlobalMinorCost D K D G J (32768*D^2) A
    ∀ y : ℝ, -(H*τ^3/v)*(1+y^2)^8 ≤ transverseAxisSix c y-
      (vertexTransverseLinear c y)^2/(4*(transverseAxisQuadratic c y-J*τ)) := by
  intro c H y
  have hd := zero_lt_one.trans_le hD
  have hv := hτ.trans_le hτv
  have hP := hwin.axis y
  have hY : 1 ≤ 1+|y| := le_add_of_nonneg_right (abs_nonneg _)
  apply transverse_global_minor hv hP hwin.minimum_upper hτ (hτv.trans hP) hK hd.le hG hJ
    (by positivity : 0 ≤ 32768*D^2) hA (hmargin.trans hP) le_rfl hK₀
    (hwin.weak y) (hwin.mixed y) (hwin.derivative y) (hb.lower_rows 4 0 (by decide))
  intro hsmall x hx
  have hYL := transverse_macro_radius hd.le hτ hY hDτ hsmall (vertex_reciprocal_radius hD hτ.le hrad)
  exact transverse_matrix_envelope P hp hY hYL hD hτ hτ₁ hrad htail hb.fifth_row hx (le_add_of_nonneg_left zero_le_one)

def transverseAxisTruncation (a : ℕ → ℝ) (n : ℕ) : ℝ[X] := ∑ i ∈ range n, monomial i (a i)

theorem transverse_axis_truncation_eval (a : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    (transverseAxisTruncation a n).eval y=∑ i ∈ range n, a i*y^i := by
  simp [transverseAxisTruncation,eval_finsetSum]

theorem transverse_axis_truncation_degree (a : ℕ → ℝ) (n : ℕ) : (transverseAxisTruncation a (n+1)).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le ..).trans (Nat.le_of_lt_succ (mem_range.mp hi))

structure TransverseLineGram (c : ℕ → ℕ → ℝ) (ρ margin : ℝ) where
  rows : ℕ
  rows_le : rows ≤ 11
  weak : Fin rows → ℝ[X]
  slope : Fin rows → ℝ[X]
  weak_degree : ∀ i, (weak i).natDegree ≤ 8
  slope_degree : ∀ i, (slope i).natDegree ≤ 1
  weak_norm : ∀ y : ℝ, ∑ i, ((weak i).eval y)^2=transverseAxisSix c y+ρ*(1+y^2)^8
  cross : ∀ y : ℝ, 2*∑ i, (weak i).eval y*(slope i).eval y=vertexTransverseLinear c y
  slope_norm : ∀ y : ℝ, ∑ i, ((slope i).eval y)^2=transverseAxisQuadratic c y-margin

theorem transverse_line_gram {c : ℕ → ℕ → ℝ} {ρ margin : ℝ}
    (hP : ∀ y, 0 < transverseAxisQuadratic c y-margin)
    (hdet : ∀ y, -ρ*(1+y^2)^8 ≤ transverseAxisSix c y-(vertexTransverseLinear c y)^2/(4*(transverseAxisQuadratic c y-margin))) :
    Nonempty (TransverseLineGram c ρ margin) := by
  let a := transverseAxisTruncation (c 0) 7+C ρ*(1+X^2)^8
  let b := C (1/2)*transverseAxisTruncation (c 1) 5
  let q := C (c 2 0-margin)+C (c 2 1)*X+C (c 2 2)*X^2
  have hea (y : ℝ) : a.eval y=transverseAxisSix c y+ρ*(1+y^2)^8 := by
    simp only [a,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one,transverse_axis_truncation_eval,
      sum_range_succ (n := 6),transverseAxisSix,vertexTransverseConstant]
  have heb (y : ℝ) : b.eval y=(1/2)*vertexTransverseLinear c y := by
    simp only [b,eval_C,eval_mul,transverse_axis_truncation_eval,vertexTransverseLinear]
  have heq (y : ℝ) : q.eval y=transverseAxisQuadratic c y-margin := by
    simp only [q,eval_add,eval_mul,eval_C,eval_X,eval_pow,transverseAxisQuadratic]; ring
  have H (y : ℝ) : (vertexTransverseLinear c y)^2 ≤
      4*(transverseAxisQuadratic c y-margin)*(transverseAxisSix c y+ρ*(1+y^2)^8) := by
    have hh : (vertexTransverseLinear c y)^2/(4*(transverseAxisQuadratic c y-margin)) ≤
        transverseAxisSix c y+ρ*(1+y^2)^8 := by linarith only [hdet y]
    simpa only [mul_comm (transverseAxisSix c y+ρ*(1+y^2)^8)] using (div_le_iff₀ (by positivity [hP y])).mp hh
  have ha (y : ℝ) : 0 ≤ a.eval y := by
    rw [hea]
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (H y)) (by positivity [hP y])
  have ht (y : ℝ) : 0 ≤ (a*q-b^2).eval y := by
    rw [eval_sub,eval_mul,eval_pow,hea,heb,heq]
    nlinarith only [H y]
  obtain ⟨m,U,V,hU,hUV,hV,hDU,hDV⟩ := line_matrix_sos a b q ha (fun y ↦ by rw [heq]; exact (hP y).le) ht
  have da : a.natDegree ≤ 16 := by
    apply natDegree_add_le_of_degree_le ((transverse_axis_truncation_degree (c 0) 6).trans (by decide))
    apply (natDegree_C_mul_le ..).trans
    compute_degree
  have dq : q.natDegree ≤ 2 := by dsimp only [q]; compute_degree
  let Z : Fin 2 → Fin m → ℝ[X] := ![U,V]
  let d : Fin 2 → ℕ := ![8,1]
  have hdeg (j : Fin 2) (i : Fin m) : (Z j i).natDegree ≤ d j := by
    fin_cases j
    · change (U i).natDegree ≤ 8
      have hh := (hDU i).trans da; omega
    · change (V i).natDegree ≤ 1
      have hh := (hDV i).trans dq; omega
  obtain ⟨r,hr,W,hW,hgram⟩ := compress_polynomial_rows d Z hdeg
  have h₀ : ∑ i, (W 0 i)^2=a := (by simpa only [sq,Z,Matrix.cons_val_zero] using hgram 0 0 : _ = _).trans hU.symm
  have h₁ : ∑ i, (W 1 i)^2=q := (by simpa [sq,Z] using hgram 1 1 : _ = _).trans hV.symm
  have h₀₁ : ∑ i, W 0 i*W 1 i=b := (by simpa [Z] using hgram 0 1 : _ = _).trans hUV.symm
  refine ⟨⟨r,by simpa [d,Fin.sum_univ_two] using hr,W 0,W 1,hW 0,hW 1,?_,?_,?_⟩⟩
  · intro y
    simpa only [eval_finsetSum,eval_pow,hea] using congrArg (fun p : ℝ[X] ↦ p.eval y) h₀
  · intro y
    have h := congrArg (fun p : ℝ[X] ↦ p.eval y) h₀₁
    simp only [eval_finsetSum,eval_mul,heb] at h
    linarith only [h]
  · intro y
    simpa only [eval_finsetSum,eval_pow,heq] using congrArg (fun p : ℝ[X] ↦ p.eval y) h₁

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
