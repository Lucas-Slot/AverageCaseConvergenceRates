import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFlowDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiniteParameterFlow

/-! Existence through unit time for the contact polynomial and the mixed
coefficient. The parameter radius is polynomial in the cutoff degree and
the normalized jet bounds. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {d : VertexPencilData} {N : ℕ} {K η a : ℝ}

theorem VertexFlowDomain.velocity_regular (h : VertexFlowDomain d N K η a)
    {z : ℝ × VertexParameters N} (hu : z.1 ∈ Icc 0 1) (hs : ‖z.2‖ ≤ a) :
    VertexVelocity.RegularAt (fun p : ℝ × VertexParameters N ↦ (d.current p.1 p.2).velocity d.E) z := by
  obtain ⟨hl,hc,_,hn,hb⟩ := h.current_bounds hu hs
  apply vertexPencilVelocity_regularAt h.height_pos h.height_le h.one_le
    (l := fun p : ℝ × VertexParameters N ↦ d.l+d.t*p.2.2.1/2)
    (c := fun p ↦ d.c+p.2.1 0) (b := fun p ↦ d.b+d.t*p.2.2.2)
    (C := fun p ↦ d.C+vertexParameterPolynomial d.t p.2)
    (Cx := fun p ↦ d.Cx+vertexParameterDerivative d.t p.2)
    (E := fun p ↦ (1-p.1) • d.E) (Ex := fun p ↦ (1-p.1) • d.Ex) (Ey := fun p ↦ (1-p.1) • d.Ey)
    (f := fun _ ↦ d.E) <;> first | exact hc | exact hl | exact hn | exact hb | fun_prop |
      (dsimp [vertexParameterPolynomial,vertexParameterDerivative]; fun_prop)

theorem VertexFlowDomain.velocity_bounds (h : VertexFlowDomain d N K η a) {u : ℝ} (hu : u ∈ Icc 0 1)
    {s : VertexParameters N} (hs : ‖s‖ ≤ a) :
    let D := d.current u s
    let V := D.velocity d.E
    let B := vertexWeight d.t d.E
    wienerMul (vertexPencil D.b D.C D.E) V.factor + wienerMul (vertexPencilX D.b D.Cx D.Ex) V.x +
      wienerMul (vertexPencilY D.b D.Ey) V.y + V.pure + V.mixed • seriesMonomial (1,1) = d.E ∧
    wienerLine V.pure = V.pure ∧ wienerVertical V.pure = 0 ∧
    ‖wienerRow 1 V.pure‖ ≤ 12*B ∧ |V.mixed| ≤ 12*B ∧ ‖wienerVertical V.x‖ ≤ 6*B ∧
    ‖V.factor‖ ≤ 18*K*B/d.t ∧ ‖V.x‖ ≤ 24*K*B/d.t ∧ ‖V.y‖ ≤ 36*K^2*B/d.t ∧
    ‖V.pure‖ ≤ 72*K^2*B/d.t := by
  let D := d.current u s
  obtain ⟨hc₀,hc₁,hcx₀,hcx₁⟩ := h.current_rows u s
  obtain ⟨hl,hc,_,hn,hb⟩ := h.current_bounds hu hs
  exact vertex_pencil_division h.height_pos h.height_le h.one_le hc hl D.C D.Cx D.E D.Ex D.Ey d.E
    hc₀ hc₁ hcx₀ hcx₁ hn hb

def vertexParameterField (d : VertexPencilData) (N : ℕ) (u : ℝ) (s : VertexParameters N) :=
  vertexParameterRate N d.t ((d.current u s).velocity d.E)

private theorem parameter_field_regular (h : VertexFlowDomain d N K η a) {z : ℝ × VertexParameters N}
    (hu : z.1 ∈ Icc 0 1) (hs : ‖z.2‖ ≤ a) :
    ContDiffAt ℝ 1 (fun p : ℝ × VertexParameters N ↦ vertexParameterField d N p.1 p.2) z := by
  let V (p : ℝ × VertexParameters N) := (d.current p.1 p.2).velocity d.E
  have H : VertexVelocity.RegularAt V z := h.velocity_regular hu hs
  have he (i : ℕ × ℕ) : ContDiffAt ℝ 1 (fun p ↦ (V p).pure i) z :=
    (lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i).contDiff.contDiffAt.comp z H.pure
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun i ↦ he (i.val+2,0)
  · exact ((he (1,0)).div_const _).prodMk (H.mixed.div_const _)

/-- The retained polynomial and mixed coefficient solve their defining
contact equations for every time in the closed unit interval. -/
theorem vertex_parameter_flow (h : VertexFlowDomain d N K η a) :
    ∃ γ : ℝ → VertexParameters N, γ 0 = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ‖γ u‖ ≤ (72*K^2*vertexWeight d.t d.E/d.t)*u ∧ ‖γ u‖ ≤ a ∧
      HasDerivWithinAt γ (vertexParameterField d N u (γ u)) (Icc 0 1) u := by
  let S := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : VertexParameters N) a
  let F (z : ℝ × VertexParameters N) := vertexParameterField d N z.1 z.2
  have hf : ContDiffOn ℝ 1 F S := fun z hz ↦
    (parameter_field_regular h (z := z) hz.1 (mem_closedBall_zero_iff.mp hz.2)).contDiffWithinAt
  let A : NNReal := ⟨a,h.radius_pos.le⟩
  let L : NNReal := ⟨72*K^2*vertexWeight d.t d.E/d.t,div_nonneg
    (mul_nonneg (by positivity) (vertexWeight_nonneg h.height_pos.le _)) h.height_pos.le⟩
  obtain ⟨γ,h₀,H⟩ := finite_parameter_unit_flow F 0 A L (show L ≤ A from h.speed) hf (by
      intro u hu s hs
      obtain ⟨_,_,_,h₁,hd,_,_,_,_,hp⟩ := h.velocity_bounds (s := s) hu (mem_closedBall_zero_iff.mp hs)
      exact vertexParameterRate_norm N h.height_pos h.one_le (vertexWeight_nonneg h.height_pos.le _)
        _ hp h₁ hd)
  refine ⟨γ,h₀,fun u hu ↦ ?_⟩
  obtain ⟨hm,hder,hdrift⟩ := H u hu
  change ‖γ u-0‖ ≤ (72*K^2*vertexWeight d.t d.E/d.t)*u at hdrift
  exact ⟨by simpa only [sub_zero] using hdrift,mem_closedBall_zero_iff.mp hm,hder⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
