import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CutoffPolynomialBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexLineEstimate

/-! Uniform polynomial dependence on the cutoff in the physical weak-line
estimate. The exponent and prefactor are chosen before the Taylor parent,
the individual vertex frame, and the cutoff. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexCostBounds {P : TaylorParent 2} (v : VertexTestFrame P) (M : ℝ) : Prop where
  contact : v.contactConstant ≤ M
  unscale : v.unscale ≤ M
  scale : v.γ⁻¹ ≤ M
  amplitude : v.a⁻¹ ≤ M
  width : v.rectangleWidth ≤ M
  mass : v.horizontalMass ≤ M

structure VertexLineCosts where
  amplitude : ℝ
  weak : ℝ
  shortParent : ℝ

def VertexTestFrame.lineCosts {P : TaylorParent 2} (v : VertexTestFrame P) (K M : ℝ) (N : ℕ) : VertexLineCosts :=
  let A := v.contactConstant
  let J := A*(1+2*A*(4*M+1))
  let K₀ := 1+K*J*((v.γ^2)⁻¹+v.unscale)*(N+2 : ℝ)^4
  let L := 8*K₀*(1+4608*(4096*K₀)^5)
  let D := vertexBootstrapConstant M L
  let I := v.secondInverse N D
  let T := v.secondRadius N D
  let s := v.lineRadius N D
  let G := 1+4096*K₀+s
  let C := 2*(1+vertexPencilConstant N D v.a*T^12*(2048*s^3+2))
  ⟨max v.unscale (I^2/v.a),2*D*C,4*(M^4+M^2+5*M)*G^2⟩

private structure BoundedVertexTest (M : ℝ) where
  parent : TaylorParent 2
  frame : VertexTestFrame parent
  bounds : VertexCostBounds frame M
  cutoff : ℕ

local macro "vertex_cost" : tactic => `(tactic| repeat' first
  | assumption
  | apply CutoffPolynomialBound.const
  | apply CutoffPolynomialBound.degree
  | apply CutoffPolynomialBound.add
  | apply CutoffPolynomialBound.mul
  | apply CutoffPolynomialBound.pow
  | apply CutoffPolynomialBound.max)

theorem vertex_uniform_costs (M K : ℝ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ {P : TaylorParent 2} (v : VertexTestFrame P), VertexCostBounds v M →
      ∀ N : ℕ, let V := v.lineCosts K M N; let B := C*(N+2 : ℝ)^d
        V.amplitude ≤ B ∧ V.weak ≤ B ∧ V.shortParent ≤ B := by
  let ι := BoundedVertexTest M
  let n (i : ι) := i.cutoff
  let A (i : ι) := i.frame.contactConstant
  let J (i : ι) := A i*(1+2*A i*(4*M+1))
  let u (i : ι) := i.frame.unscale
  let g (i : ι) := i.frame.γ⁻¹
  let a (i : ι) := i.frame.a⁻¹
  let K₀ (i : ι) := 1+K*J i*((i.frame.γ^2)⁻¹+u i)*(n i+2 : ℝ)^4
  let L (i : ι) := 8*K₀ i*(1+4608*(4096*K₀ i)^5)
  let D (i : ι) := vertexBootstrapConstant M (L i)
  let E (i : ι) := vertexPencilConstant (n i) (D i) i.frame.a
  let I (i : ι) := i.frame.secondInverse (n i) (D i)
  let T (i : ι) := i.frame.secondRadius (n i) (D i)
  let s (i : ι) := i.frame.lineRadius (n i) (D i)
  let G (i : ι) := 1+4096*K₀ i+s i
  let C (i : ι) := 2*(1+E i*(T i)^12*(2048*(s i)^3+2))
  let U (i : ι) := max (u i) ((I i)^2*a i)
  let W (i : ι) := 2*D i*C i
  let S (i : ι) := 4*(M^4+M^2+5*M)*(G i)^2
  have hA : CutoffPolynomialBound n A := CutoffPolynomialBound.of_nonnegative (fun i ↦ by
    have := i.frame.amplitude_pos
    dsimp [A,VertexTestFrame.contactConstant]; positivity) (fun i ↦ i.bounds.contact)
  have hJ : CutoffPolynomialBound n J := by dsimp only [J]; vertex_cost
  have hu : CutoffPolynomialBound n u := CutoffPolynomialBound.of_nonnegative
    (fun i ↦ i.frame.unscale_pos.le) (fun i ↦ i.bounds.unscale)
  have hg : CutoffPolynomialBound n g := CutoffPolynomialBound.of_nonnegative
    (fun i ↦ inv_nonneg.mpr i.frame.scale_pos.le) (fun i ↦ i.bounds.scale)
  have ha : CutoffPolynomialBound n a := CutoffPolynomialBound.of_nonnegative
    (fun i ↦ inv_nonneg.mpr i.frame.amplitude_pos.le) (fun i ↦ i.bounds.amplitude)
  have hwidth : CutoffPolynomialBound n (fun i ↦ i.frame.rectangleWidth) := CutoffPolynomialBound.of_nonnegative
    (fun i ↦ by dsimp [VertexTestFrame.rectangleWidth]; positivity) (fun i ↦ i.bounds.width)
  have hmass : CutoffPolynomialBound n (fun i ↦ i.frame.horizontalMass) := CutoffPolynomialBound.of_nonnegative
    (fun i ↦ by dsimp [VertexTestFrame.horizontalMass]; positivity) (fun i ↦ i.bounds.mass)
  have hK : CutoffPolynomialBound n K₀ := by
    simp only [K₀,← inv_pow]; vertex_cost
  have hL : CutoffPolynomialBound n L := by dsimp only [L]; vertex_cost
  have hD : CutoffPolynomialBound n D := by dsimp only [D,vertexBootstrapConstant]; vertex_cost
  have hAx : CutoffPolynomialBound n (fun i ↦ vertexAxisConstant (D i)) := by
    dsimp only [vertexAxisConstant]; vertex_cost
  have hDc : CutoffPolynomialBound n (fun i ↦ vertexDepthConstant (D i)) := by
    dsimp only [vertexDepthConstant]; vertex_cost
  have hE : CutoffPolynomialBound n E := by
    simp only [E,vertexPencilConstant,div_eq_mul_inv]; vertex_cost
  have hI : CutoffPolynomialBound n I := by dsimp only [I,VertexTestFrame.secondInverse]; vertex_cost
  have hT : CutoffPolynomialBound n T := by dsimp only [T,VertexTestFrame.secondRadius]; vertex_cost
  have hs : CutoffPolynomialBound n s := by dsimp only [s,VertexTestFrame.lineRadius]; vertex_cost
  have hG : CutoffPolynomialBound n G := by dsimp only [G]; vertex_cost
  have hC : CutoffPolynomialBound n C := by dsimp only [C]; vertex_cost
  have hU : CutoffPolynomialBound n U := by dsimp only [U]; vertex_cost
  have hW : CutoffPolynomialBound n W := by dsimp only [W]; vertex_cost
  have hS : CutoffPolynomialBound n S := by dsimp only [S]; vertex_cost
  obtain ⟨B,d,hB,hh⟩ := hU.max (hW.max hS)
  refine ⟨B,d,hB,?_⟩
  intro P v hv N V₀ B₀
  let i : ι := ⟨P,v,hv,N⟩
  have h := (le_abs_self _).trans (hh i)
  have h₁ := (le_max_left (U i) (max (W i) (S i))).trans h
  have h₂ := ((le_max_left (W i) (S i)).trans (le_max_right (U i) _)).trans h
  have h₃ := ((le_max_right (W i) (S i)).trans (le_max_right (U i) _)).trans h
  refine ⟨?_,h₂,h₃⟩
  change max (u i) ((I i)^2/i.frame.a) ≤ _
  simpa only [div_eq_mul_inv] using h₁

theorem vertex_uniform_line_estimate :
    ∃ c : ℝ, 0 < c ∧ ∀ {M : ℝ}, 1 ≤ M → ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (P : TaylorParent 2) (v : VertexTestFrame P) (N : ℕ) {r t τ : ℝ},
      VertexCostBounds v M → VertexFrameBounds v t τ M → 0 ≤ r → v.covers r (1/128) →
      |v.γ*v.neck| ≤ c → ‖v.quartic‖ ≤ c → v.a*v.coeff 0 2 ≤ 1/2 →
      let B := C*(N+2 : ℝ)^d
      chartCertificate P.f r (B*(3/4)^(N+3)) (B*(384*9^(N+4))) (8*(N+5)+1) ∨
        v.lineJetSize ≤ B*(t+1/(P.L : ℝ)^2) := by
  obtain ⟨c,K,hc,_,H⟩ := vertex_parent_line_estimate
  refine ⟨c,hc,?_⟩
  intro M hM
  obtain ⟨C,d,hC,H'⟩ := vertex_uniform_costs M K
  refine ⟨C,d,hC,?_⟩
  intro P v N r t τ hcost hj hr hcov hb hq hδ B
  obtain ⟨hU,hW,hS⟩ := H' v hcost N
  have hh := H P v N hj hr hcov hb hq hδ
  let V := v.lineCosts K M N
  change chartCertificate P.f r (V.amplitude*(3/4)^(N+3)) (V.amplitude*(384*9^(N+4))) (8*(N+5)+1) ∨
    v.lineJetSize ≤ V.weak*t+V.shortParent/(P.L : ℝ)^2 at hh
  rcases hh with hh|hh
  · exact Or.inl (hh.weaken_bounds (mul_le_mul_of_nonneg_right hU (by positivity))
      (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl)
  · right
    apply hh.trans
    have ht := (sq_nonneg _).trans hj.ratio
    exact (add_le_add (mul_le_mul_of_nonneg_right hW ht)
      (div_le_div_of_nonneg_right hS (sq_nonneg _))).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
