import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFlowDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerMovingEvaluation

/-! Spatial and parameter derivatives of the current pencil. The derivative
of the retained polynomial along its parameter flow is the actual cutoff
of the pure output of division. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertexParameter_gradient {N : ℕ} (t : ℝ) (s : VertexParameters N) :
    HasWienerGradient (wienerEval (vertexParameterPolynomial t s))
      (vertexParameterDerivative t s,0) := by
  let f (i : Fin (N+1)) := s.1 i • seriesMonomial (i.val+2,0)
  let g (i : Fin (N+1)) := monomialGradient (i.val+2,0) (s.1 i)
  have hh := HasWienerGradient.tsum (F := f) (G := g) (hasSum_fintype _).summable (hasSum_fintype _).summable
    (fun i ↦ wiener_monomial_gradient _ _)
  simp only [tsum_fintype] at hh
  have hg : ∑ i, g i = (∑ i : Fin (N+1),
      ((i.val+2 : ℝ)*s.1 i) • seriesMonomial (i.val+1,0),0) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,g,monomialGradient,mul_comm]
  rw [hg] at hh
  have H := (wiener_monomial_gradient (1,0) (t*s.2.1)).add_series hh
  simpa [f,vertexParameterPolynomial,vertexParameterDerivative,monomialGradient,Prod.mk_add_mk] using H

theorem vertexPencil_gradient (b : ℝ) {C Cx E Ex Ey : BidiskWiener}
    (hC : HasWienerGradient (wienerEval C) (Cx,0))
    (hE : HasWienerGradient (wienerEval E) (Ex,Ey)) :
    HasWienerGradient (wienerEval (vertexPencil b C E)) (vertexPencilX b Cx Ex,vertexPencilY b Ey) := by
  have hh := (((wiener_monomial_gradient (2,2) 1).add_series
    (wiener_monomial_gradient (1,1) (2*b))).add_series hC).add_series hE
  simpa [vertexPencil,vertexPencilX,vertexPencilY,monomialGradient,Prod.mk_add_mk] using hh

theorem vertexCurrent_gradient {d : VertexPencilData} {N : ℕ} (u : ℝ) (s : VertexParameters N)
    (hC : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey)) :
    let D := d.current u s
    HasWienerGradient (wienerEval (vertexPencil D.b D.C D.E)) (vertexPencilX D.b D.Cx D.Ex,
      vertexPencilY D.b D.Ey) := by
  apply vertexPencil_gradient
  · simpa [VertexPencilData.current,Prod.mk_add_mk] using hC.add_series (vertexParameter_gradient d.t s)
  · exact hE.smul_series (1-u)

def vertexPolynomialMap (N : ℕ) (t : ℝ) : VertexParameters N →L[ℝ] BidiskWiener :=
  let lin := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
  let high (i : Fin (N+1)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N+1) ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
  (t • lin).smulRight (seriesMonomial (1,0)) +
    ∑ i : Fin (N+1), (high i).smulRight (seriesMonomial (i.val+2,0))

theorem vertexPolynomialMap_apply {N : ℕ} (t : ℝ) (s : VertexParameters N) :
    vertexPolynomialMap N t s = vertexParameterPolynomial t s := by
  simp [vertexPolynomialMap,vertexParameterPolynomial,ContinuousLinearMap.smulRight_apply]

theorem vertexCurrent_time_derivative {N : ℕ} (d : VertexPencilData) {γ : ℝ → VertexParameters N}
    {I : Set ℝ} {u : ℝ} (ht : 0 < d.t) (V : VertexVelocity) (hp : wienerVertical V.pure = 0)
    (hγ : HasDerivWithinAt γ (vertexParameterRate N d.t V) I u) :
    HasDerivWithinAt (fun v ↦ let D := d.current v (γ v)
      vertexPencil D.b D.C D.E)
      (V.mixed • seriesMonomial (1,1) + vertexCutoff (N+2) V.pure - d.E) I u := by
  let dγ := vertexParameterRate N d.t V
  have hP := (vertexPolynomialMap N d.t).hasFDerivAt.comp_hasDerivWithinAt u hγ
  change HasDerivWithinAt (fun v ↦ vertexPolynomialMap N d.t (γ v)) (vertexPolynomialMap N d.t dγ) I u at hP
  simp only [vertexPolynomialMap_apply] at hP
  obtain ⟨hP',hb'⟩ := vertexParameterRate_polynomial N ht V hp
  change vertexParameterPolynomial d.t dγ = _ at hP'
  change 2*d.t*dγ.2.2 = _ at hb'
  have hb : HasDerivWithinAt (fun v ↦ (γ v).2.2) dγ.2.2 I u :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin (N+1) → ℝ) (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt u hγ
  have hmix := (((hb.const_mul d.t).const_add d.b).const_mul 2).smul_const (seriesMonomial (1,1))
  have hE := ((hasDerivWithinAt_const u I (1 : ℝ)).sub (hasDerivWithinAt_id u I)).smul_const d.E
  have H := ((((hasDerivWithinAt_const u I (seriesMonomial (2,2))).add hmix).add
    ((hasDerivWithinAt_const u I d.C).add hP)).add hE)
  simpa only [VertexPencilData.current,vertexPencil,zero_add,zero_sub,neg_smul,one_smul,
    ← mul_assoc,hb',hP',sub_eq_add_neg,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,id_eq] using! H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
