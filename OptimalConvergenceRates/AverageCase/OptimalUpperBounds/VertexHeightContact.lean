import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexHeightTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexAxisSlope

/-! Failure of the vertex height test bounds the height by a polynomial in
the cutoff degree times the pure error, squared mixed error and squared
mixed scalar. The constants are uniform in the height. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexPencilData.HasVertexJets (d : VertexPencilData) : Prop where
  constant : wienerVertical d.C = d.t^2 • seriesMonomial (0,0)
  linear : wienerRow 1 d.C = (2*d.l) • seriesMonomial (0,0)
  derivative_constant : wienerVertical d.Cx = (2*d.l) • seriesMonomial (0,0)
  derivative_linear : wienerRow 1 d.Cx = (2*d.c) • seriesMonomial (0,0)

private def vertexTolerance (N : ℕ) : ℝ := (2^40*(N+2 : ℝ)^2)⁻¹

private theorem vertexTolerance_bounds (N : ℕ) :
    0 < vertexTolerance N ∧ vertexTolerance N ≤ (2 : ℝ)⁻¹^40 ∧
    (N+2 : ℝ)^2*(65536*vertexTolerance N) = 1/2^24 := by
  have hn : 1 ≤ (N+2 : ℝ) := by linarith only [show (0 : ℝ) ≤ N by positivity]
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hn) (by norm_num : (0 : ℝ) ≤ 2^40)
  refine ⟨by dsimp [vertexTolerance]; positivity,?_,?_⟩
  · rw [inv_pow]
    exact inv_anti₀ (by norm_num) ((by norm_num : (2 : ℝ)^40 = 2^40*1).le.trans h)
  · dsimp [vertexTolerance]
    field_simp
    <;> ring

private theorem vertex_flow_domain_of_errors {d : VertexPencilData} (N : ℕ)
    (ht : 0 < d.t) (ht' : d.t ≤ 1) (hC : ‖d.C‖ ≤ 1) (hCx : ‖d.Cx‖ ≤ 12)
    (hc : |d.c| ≤ 1/4) (hj : d.HasVertexJets)
    (hn : ∀ x : ℝ, |x| ≤ 1/2 → 0 ≤ (wienerEval d.series (x,0)).re)
    (hb : |d.b| ≤ vertexTolerance N*d.t)
    (hE : ‖d.E‖ ≤ vertexTolerance N*d.t) (hx : ‖d.Ex‖ ≤ vertexTolerance N*d.t)
    (hy : ‖d.Ey‖ ≤ vertexTolerance N*d.t) (hv : ‖wienerVertical d.E‖ ≤ vertexTolerance N*d.t^2)
    (hvy : ‖wienerVertical d.Ey‖ ≤ vertexTolerance N*d.t^2) :
    VertexFlowDomain d N 16 (1/2^20) (65536*vertexTolerance N) := by
  let β := vertexTolerance N
  obtain ⟨hβ,hβ',hN⟩ := vertexTolerance_bounds N
  have h₁ : β ≤ 1 := hβ'.trans (by norm_num)
  have he : β ≤ (1/2^20 : ℝ)/2 := hβ'.trans (by norm_num)
  have he' : β ≤ (1/2^20 : ℝ) := he.trans (by norm_num)
  have hm : d.C (0,0) = d.t^2 := by
    rw [← wienerRow_coefficient _ 0 0,wienerRow_zero,hj.constant]; simp [seriesMonomial]
  have hlin : d.C (1,0) = 2*d.l := by
    rw [← wienerRow_coefficient _ 1 0,hj.linear]; simp [seriesMonomial]
  have hs := vertex_axis_slope d ht ht' hC hm hlin
    (hE.trans (mul_le_of_le_one_left ht.le h₁)) (hv.trans (mul_le_of_le_one_left (sq_nonneg _) h₁)) hn
  refine ⟨ht,ht',by linarith only [hC,hCx],by linarith only [hs,ht],hc,?_,
    hj.constant,hj.linear,hj.derivative_constant,hj.derivative_linear,
    hE.trans (mul_le_mul_of_nonneg_right he' ht.le),hx.trans (mul_le_mul_of_nonneg_right he' ht.le),
    hy.trans (mul_le_mul_of_nonneg_right he' ht.le),hv.trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _)),
    hvy.trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _)),by norm_num,by positivity,?_,?_,?_⟩
  · exact hb.trans ((mul_le_mul_of_nonneg_right he ht.le).trans_eq (by ring))
  · rw [hN]; norm_num
  · exact (mul_le_mul_of_nonneg_left hβ' (by norm_num : (0 : ℝ) ≤ 65536)).trans (by norm_num)
  · have hh : ‖wienerVertical d.E‖/d.t ≤ β*d.t :=
      (div_le_iff₀ ht).mpr (hv.trans_eq (by ring))
    change 72*16^2*(‖d.E‖+‖wienerVertical d.E‖/d.t)/d.t ≤ 65536*β
    apply (div_le_iff₀ ht).mpr
    change ‖d.E‖ ≤ β*d.t at hE
    nlinarith only [hh,hE,mul_nonneg hβ.le ht.le]

/-- The second contact inequality on the normalized real vertex line.
The cutoff exponent four comes from the two powers of the degree in the
derivative budget and from squaring the mixed error comparison. -/
theorem failed_vertex_height_contact {d : VertexPencilData} (N : ℕ)
    (ht : 0 < d.t) (ht' : d.t ≤ 1) (hC : ‖d.C‖ ≤ 1) (hCx : ‖d.Cx‖ ≤ 12)
    (hc : |d.c| ≤ 1/4) (hj : d.HasVertexJets) (hline : wienerLine d.C = d.C)
    (hgrad : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hEgrad : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey))
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (wienerEval d.series (x,y)).re)
    {q₀ q₁ : ℝ} (hE : ‖d.E‖ ≤ q₁) (hx : ‖d.Ex‖ ≤ q₁) (hy : ‖d.Ey‖ ≤ q₁)
    (hv : ‖wienerVertical d.E‖ ≤ q₀) (hvy : ‖wienerVertical d.Ey‖ ≤ q₀)
    (hfail : ¬ ∃ H : ℝ, 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧ LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ wienerEval d.series (z 0,z 1)) (1/16) H 384 4) :
    d.t^2 ≤ 2^80*(N+2 : ℝ)^4*(d.b^2+q₀+q₁^2) := by
  let β := vertexTolerance N
  obtain ⟨hβ,hβ',_⟩ := vertexTolerance_bounds N
  have h₀ := (norm_nonneg _).trans hv
  have h₁ := (norm_nonneg _).trans hE
  by_contra! h
  have heq : β^2*(2^80*(N+2 : ℝ)^4) = 1 := by
    dsimp [β,vertexTolerance]
    field_simp
    <;> ring
  have H := mul_le_mul_of_nonneg_left h.le (sq_nonneg β)
  rw [← mul_assoc,heq,one_mul] at H
  have hab : |d.b| ≤ β*d.t := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hβ.le ht.le)
    rw [sq_abs,mul_pow]
    linarith only [H,h₀,sq_nonneg q₁]
  have hq : q₁ ≤ β*d.t := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hβ.le ht.le)
    rw [mul_pow]
    linarith only [H,h₀,sq_nonneg d.b]
  have hq₀ : q₀ ≤ β*d.t^2 := by
    have hh : β^2 ≤ β := by rw [sq]; exact mul_le_of_le_one_right hβ.le (hβ'.trans (by norm_num))
    nlinarith only [H,sq_nonneg d.b,sq_nonneg q₁,mul_le_mul_of_nonneg_right hh (sq_nonneg d.t)]
  have hdom := vertex_flow_domain_of_errors N ht ht' hC hCx hc hj (fun x hx' ↦
    by simpa using hn x 0 (max_le (by simpa using hx') (by norm_num))) hab
    (hE.trans hq) (hx.trans hq) (hy.trans hq) (hv.trans hq₀) (hvy.trans hq₀)
  exact hfail (by convert! vertex_height_test hdom hline hgrad hEgrad hn using 1 <;> norm_num)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
