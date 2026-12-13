import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolynomialParameters
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexVelocityRegularity

/-! The finite parameter ball for the contact deformation. Perturbing the
retained polynomial only changes its derivative by a polynomial factor in
the cutoff degree. The linear and mixed parameters are measured at scale t. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexPencilData where
  t : ℝ
  l : ℝ
  c : ℝ
  b : ℝ
  C : BidiskWiener
  Cx : BidiskWiener
  E : BidiskWiener
  Ex : BidiskWiener
  Ey : BidiskWiener

def VertexPencilData.current (d : VertexPencilData) {N : ℕ} (u : ℝ) (s : VertexParameters N) :
    VertexPencilData where
  t := d.t
  l := d.l+d.t*s.2.1/2
  c := d.c+s.1 0
  b := d.b+d.t*s.2.2
  C := d.C+vertexParameterPolynomial d.t s
  Cx := d.Cx+vertexParameterDerivative d.t s
  E := (1-u) • d.E
  Ex := (1-u) • d.Ex
  Ey := (1-u) • d.Ey

def VertexPencilData.velocity (d : VertexPencilData) (f : BidiskWiener) : VertexVelocity :=
  vertexPencilVelocity d.t d.l d.c d.b d.C d.Cx d.E d.Ex d.Ey f

/-- Conditions on the initial polynomial, true remainder and parameter
radius for a unit-time deformation at cutoff degree N+2. -/
structure VertexFlowDomain (d : VertexPencilData) (N : ℕ) (K η a : ℝ) : Prop where
  height_pos : 0 < d.t
  height_le : d.t ≤ 1
  norm_bound : 2+‖d.C‖+‖d.Cx‖ ≤ K
  slope : |d.l| ≤ (K-1)*d.t
  quadratic : |d.c| ≤ 1/4
  mixed : |d.b| ≤ η*d.t/2
  C_zero : wienerVertical d.C = d.t^2 • seriesMonomial (0,0)
  C_one : wienerRow 1 d.C = (2*d.l) • seriesMonomial (0,0)
  Cx_zero : wienerVertical d.Cx = (2*d.l) • seriesMonomial (0,0)
  Cx_one : wienerRow 1 d.Cx = (2*d.c) • seriesMonomial (0,0)
  bulk : ‖d.E‖ ≤ η*d.t
  bulk_x : ‖d.Ex‖ ≤ η*d.t
  bulk_y : ‖d.Ey‖ ≤ η*d.t
  axis : ‖wienerVertical d.E‖ ≤ η*d.t^2
  axis_y : ‖wienerVertical d.Ey‖ ≤ η*d.t^2
  tolerance : 512*K^2*η ≤ 1
  radius_pos : 0 < a
  radius_degree : (N+2 : ℝ)^2*a ≤ 1/4
  radius_mixed : a ≤ η/2
  speed : 72*K^2*vertexWeight d.t d.E/d.t ≤ a

variable {d : VertexPencilData} {N : ℕ} {K η a : ℝ}

theorem VertexFlowDomain.one_le (h : VertexFlowDomain d N K η a) : 1 ≤ K := by
  linarith only [h.norm_bound,norm_nonneg d.C,norm_nonneg d.Cx]

theorem VertexFlowDomain.current_rows (h : VertexFlowDomain d N K η a) (u : ℝ) (s : VertexParameters N) :
    let D := d.current u s
    wienerVertical D.C = d.t^2 • seriesMonomial (0,0) ∧
    wienerRow 1 D.C = (2*D.l) • seriesMonomial (0,0) ∧
    wienerVertical D.Cx = (2*D.l) • seriesMonomial (0,0) ∧
    wienerRow 1 D.Cx = (2*D.c) • seriesMonomial (0,0) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := vertexParameter_rows d.t s
  have hl : 2*(d.l+d.t*s.2.1/2) = 2*d.l+d.t*s.2.1 := by ring
  simp [VertexPencilData.current,h₀,h₁,h₂,h₃,h.C_zero,h.C_one,h.Cx_zero,h.Cx_one,
    hl,mul_add,add_smul]

theorem VertexFlowDomain.current_bounds (h : VertexFlowDomain d N K η a) {u : ℝ} (hu : u ∈ Icc 0 1)
    {s : VertexParameters N} (hs : ‖s‖ ≤ a) :
    let D := d.current u s
    |D.l| ≤ K*d.t ∧ |D.c| ≤ 1/2 ∧ |D.b| ≤ η*d.t ∧ 1+‖D.C‖+‖D.Cx‖ ≤ K ∧
      3*K*vertexWeight d.t (D.E-wienerShift (1,0) D.Ex) +
      2*d.t*vertexWeight d.t (D.b • seriesMonomial (0,1)+(1/2 : ℝ) • D.Ex) +
      12*K^2*vertexWeight d.t (D.b • seriesMonomial (1,0)+(1/2 : ℝ) • D.Ey) ≤ d.t/8 := by
  intro D
  have hn : 1 ≤ (N+2 : ℝ) := by linarith only [show (0 : ℝ) ≤ N by positivity]
  have hn₂ : (N+2 : ℝ) ≤ (N+2 : ℝ)^2 := by nlinarith only [hn,sq_nonneg ((N+2 : ℝ)-1)]
  have ha := h.radius_pos.le
  have hdeg := h.radius_degree
  have hdegree := (mul_le_mul_of_nonneg_right hn₂ ha).trans hdeg
  have ha' : a ≤ 1/4 := (le_mul_of_one_le_left ha hn).trans hdegree
  have hsl : |s.2.1| ≤ a := (le_max_left .. : |s.2.1| ≤ ‖s.2‖).trans
    ((le_max_right .. : ‖s.2‖ ≤ ‖s‖).trans hs)
  have hsm : |s.2.2| ≤ a := (le_max_right .. : |s.2.2| ≤ ‖s.2‖).trans
    ((le_max_right .. : ‖s.2‖ ≤ ‖s‖).trans hs)
  have hsc : |s.1 0| ≤ a := (norm_le_pi_norm s.1 0).trans ((le_max_left ..).trans hs)
  have hl : |D.l| ≤ K*d.t := by
    apply (abs_add_le ..).trans
    rw [abs_div,abs_mul,abs_of_pos h.height_pos,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [h.slope,mul_le_mul_of_nonneg_left (hsl.trans ha') h.height_pos.le,h.height_pos.le]
  have hc : |D.c| ≤ 1/2 := (abs_add_le ..).trans (by linarith only [h.quadratic,hsc,ha'])
  have hb : |D.b| ≤ η*d.t := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos h.height_pos]
    nlinarith only [h.mixed,mul_le_mul_of_nonneg_left (hsm.trans h.radius_mixed) h.height_pos.le]
  obtain ⟨hp,hp'⟩ := vertexParameter_norms h.height_pos.le h.height_le s
  have hP := hp.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hdegree)
  have hP' := hp'.trans ((mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans hdeg)
  have hC := norm_add_le d.C (vertexParameterPolynomial d.t s)
  have hCx := norm_add_le d.Cx (vertexParameterDerivative d.t s)
  have hum : |1-u| ≤ 1 := abs_le.mpr ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  have hmul (v : BidiskWiener) : ‖(1-u) • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hum
  have haxis (v : BidiskWiener) : ‖wienerVertical ((1-u) • v)‖ ≤ ‖wienerVertical v‖ := by
    rw [map_smul]; apply hmul
  refine ⟨hl,hc,hb,?_,(vertex_pencil_budget h.height_pos h.height_le h.one_le
    (by linarith only [h.radius_pos,h.radius_mixed]) h.tolerance hb D.E D.Ex D.Ey
    ((hmul _).trans h.bulk) ((hmul _).trans h.bulk_x) ((hmul _).trans h.bulk_y)
    ((haxis _).trans h.axis) ((haxis _).trans h.axis_y)).1⟩
  change 1+‖d.C+vertexParameterPolynomial d.t s‖+‖d.Cx+vertexParameterDerivative d.t s‖ ≤ _
  linarith only [hC,hCx,hP,hP',h.norm_bound]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
