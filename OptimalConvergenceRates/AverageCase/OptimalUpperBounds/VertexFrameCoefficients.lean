import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledVertexParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolarization

/-! Identification of the ordinary Taylor coefficients used in the vertex tests
with the real tensor rows used to select and measure the moving vertex. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexFrameLinear (n e : Fin 2 → ℝ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  (ContinuousLinearMap.proj 0).smulRight (realSlice n)+(ContinuousLinearMap.proj 1).smulRight (realSlice e)

def vertexFrameSeries (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (n e : Fin 2 → ℝ) :=
  p.compContinuousLinearMap (vertexFrameLinear n e)

theorem vertexFrameSeries_analytic {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    {x : Fin 2 → ℝ} (hp : HasFPowerSeriesAt f p (realSlice x)) (n e : Fin 2 → ℝ) :
    HasFPowerSeriesAt (f ∘ vertexFrameChart x n e) (vertexFrameSeries p n e) 0 := by
  let g (z : Fin 2 → ℂ) := f (realSlice x+z)
  have hg : HasFPowerSeriesAt g p (vertexFrameLinear n e 0) := by
    simpa [g,add_comm] using hp.comp_sub (-realSlice x)
  have he : f ∘ vertexFrameChart x n e = g ∘ vertexFrameLinear n e := by
    funext z
    simp [Function.comp_apply,vertexFrameChart,vertexFrameLinear,g,add_assoc]
  rw [he]
  exact hg.compContinuousLinearMap

theorem vertex_frame_diagonal (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (n e v : Fin 2 → ℝ) (k : ℕ) :
    (k.factorial : ℝ)*directionalCoeff (vertexFrameSeries p n e) (realSlice v) k =
      iteratedFDeriv ℝ k (realChartValue P.f) x (fun _ ↦ (v 0) • n+(v 1) • e) := by
  let w := (v 0) • n+(v 1) • e
  have he : vertexFrameLinear n e (realSlice v) = realSlice w := by
    funext i
    simp [vertexFrameLinear,realSlice,w,smul_eq_mul]
  have hr := realSlice_tensor (k := k) isOpen_ball (fun z hz ↦ P.family.analytic z (ball_subset_closedBall hz))
    x (by rwa [mem_ball_zero_iff,norm_realSlice_eq]) (fun _ ↦ w)
  change _ = iteratedFDeriv ℝ k (fun y ↦ (P.f (realSlice y)).re) x (fun _ ↦ w)
  rw [hr]
  change (k.factorial : ℝ)*(p k (fun _ ↦ vertexFrameLinear n e (realSlice v))).re = _
  rw [he]
  obtain ⟨R,H⟩ := hp
  simpa [nsmul_eq_mul] using congrArg Complex.re (H.factorial_smul (realSlice w) k)

theorem vertex_frame_coeff (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (n e : Fin 2 → ℝ) (i j : ℕ) :
    vertexJetCoeff (vertexFrameSeries p n e) i j =
      vertexJets (realChartValue P.f) e n (i+j) x ⟨i,by omega⟩ := by
  let k := i+j
  let V := iteratedFDeriv ℝ k (realChartValue P.f) x
  let q := vertexFrameSeries p n e
  let b (l : ℕ) := (k.choose l : ℝ)*V (vertexAxes e n k (k-l))
  have hk : i ≤ k := by dsimp [k]; omega
  have ha := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall
    (mem_ball_zero_iff.mpr (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have he : Polynomial.C (k.factorial : ℝ)*(realBinaryRow q k) =
      ∑ l ∈ range (k+1), monomial (k-l) (b l) := by
    apply Polynomial.funext
    intro z
    rw [eval_mul,eval_C,realBinaryRow_eval,vertex_frame_diagonal P hx hp n e ![z,1] k]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,one_smul]
    rw [add_comm (z • n) e,← one_smul ℝ e,vertex_diagonal_expansion ha e n 1 z k]
    simp only [eval_finsetSum,eval_monomial,one_pow,one_mul,b,V]
    apply sum_congr rfl
    intro l _; ring
  have hcoeff := congrArg (fun f : ℝ[X] ↦ f.coeff i) he
  change (Polynomial.C (k.factorial : ℝ)*(realBinaryRow q k)).coeff i =
    (∑ l ∈ range (k+1), monomial (k-l) (b l)).coeff i at hcoeff
  rw [coeff_C_mul,finsetSum_coeff,sum_eq_single (k-i)] at hcoeff
  · have hki : k-(k-i)=i := by omega
    rw [hki,coeff_monomial_same] at hcoeff
    have hh := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le k i)
    rw [hki] at hh
    have hcast : (k.choose (k-i) : ℝ)*((k-i).factorial : ℝ)*(i.factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hh
    change (realBinaryRow q k).coeff i = V (vertexAxes e n k i)/(((k-i).factorial : ℝ)*i.factorial)
    rw [eq_div_iff (by positivity)]
    change (k.factorial : ℝ)*(realBinaryRow q k).coeff i = (k.choose (k-i) : ℝ)*V (vertexAxes e n k (k-(k-i))) at hcoeff
    rw [hki] at hcoeff
    apply mul_left_cancel₀ (a := (k.choose (k-i) : ℝ)) (by exact_mod_cast (Nat.choose_pos (Nat.sub_le k i)).ne')
    calc _ = ((k.choose (k-i) : ℝ)*((k-i).factorial : ℝ)*i.factorial)*(realBinaryRow q k).coeff i := by ring
         _ = _ := by rw [hcast,hcoeff]
  · intro l hl hn
    rw [coeff_monomial]
    split_ifs with h
    · exfalso
      have := mem_range.mp hl
      omega
    · rfl
  · intro h
    exact (h (mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..)))).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
