import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexDepthInequality
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexParentLongitudinal

/-! Absorption of the weak quadratic coefficient using the second six-point
test and the retained matrix pencil on the same parent. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_quadratic_absorption {x t B E γ W A s q : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hB : B=max x t) (hE : 0 ≤ E) (hW : 0 ≤ W) (hs : 0 < s)
    (hγ : 4*E*γ ≤ 1) (hlarge : 4*E*W*A ≤ s)
    (hpencil : x ≤ E*(γ*B+W*(q+2*t))) (hline : q ≤ A*B/s+2048*t*s^3) :
    B ≤ 2*(1+E*W*(2048*s^3+2))*t := by
  have hb : 0 ≤ B := hB ▸ hx.trans (le_max_left ..)
  have hh : B ≤ x+t := by
    rw [hB]; exact max_le (le_add_of_nonneg_right ht) (le_add_of_nonneg_left hx)
  have h₁ := mul_le_mul_of_nonneg_right hγ hb
  have h₂ : E*W*(A*B/s) ≤ B/4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply le_of_mul_le_mul_right (a := s) _ hs
    convert mul_le_mul_of_nonneg_right hlarge hb using 1 <;> field_simp [hs.ne'] <;> ring
  have h₃ := mul_le_mul_of_nonneg_left hline (mul_nonneg hE hW)
  nlinarith only [hpencil,hh,h₁,h₂,h₃]

def vertexPencilConstant (N : ℕ) (D a : ℝ) := 2^40*(N+2 : ℝ)^2*vertexDepthConstant D/a

theorem vertexPencilConstant_nonneg (N : ℕ) {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) :
    0 ≤ vertexPencilConstant N D a := by
  dsimp [vertexPencilConstant,vertexDepthConstant,vertexAxisConstant]
  positivity

theorem vertex_parent_small_quadratic {P : TaylorParent 2} {v : VertexTestFrame P} {t τ D : ℝ}
    (N : ℕ) {r s : ℝ} (h : VertexDepthData v t τ (max |v.coeff 0 2| t) D)
    (hr : v.covers r (1/16)) (hδ : v.a*v.coeff 0 2 ≤ 1/2) (hR : ‖v.quartic‖ ≤ 1/4096)
    (h₄ : |v.coeff 0 4| ≤ t) (hs : 1 ≤ s) (hL : s ≤ (P.L : ℝ)/2)
    (hγ : 4*vertexPencilConstant N D v.a*v.γ ≤ 1)
    (hlarge : 4*vertexPencilConstant N D v.a*v.T^12*(1024*(D+1)) ≤ s) :
    chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*(384*9^(N+4))) (8*(N+5)+1) ∨
      max |v.coeff 0 2| t ≤ 2*(1+vertexPencilConstant N D v.a*v.T^12*(2048*s^3+2))*t := by
  rcases vertex_parent_depth_inequality h N hr hδ hR with H|H
  · exact Or.inl H
  right
  let E := vertexPencilConstant N D v.a
  let B := max |v.coeff 0 2| t
  let q := |v.coeff 0 3|+|v.coeff 0 5|
  have hdir : ‖(![0,1] : Fin 2 → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i; fin_cases i <;> norm_num
  have hh := (vertex_longitudinal_samples P v.analytic ![0,1] hdir (t := t) hs hL)
  simp only [vertex_axis_coeff] at hh
  have hline := vertex_longitudinal_refinement hs (zero_le_one.trans h.one_le)
    ((abs_nonneg _).trans (le_max_left ..)) h.height (hh h₄ h.parent).2
  have he := vertexPencilConstant_nonneg N (zero_le_one.trans h.one_le) v.amplitude_pos.le
  apply vertex_quadratic_absorption (x := |v.coeff 0 2|) (q := q) (abs_nonneg _)
    ((sq_nonneg _).trans h.ratio) rfl he (by positivity) (zero_lt_one.trans_le hs) hγ hlarge _ hline
  have ha := v.amplitude_pos
  have hx : |v.coeff 0 2| ≤ E*(v.γ*B+v.T^12*vertexHighMass v.coeff t) := by
    apply le_of_mul_le_mul_left (a := v.a) _ ha
    apply H.trans_eq
    dsimp only [E,vertexPencilConstant,B]
    field_simp [ha.ne']
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ he
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity))
  dsimp [vertexHighMass,q]
  linarith only [h₄]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
