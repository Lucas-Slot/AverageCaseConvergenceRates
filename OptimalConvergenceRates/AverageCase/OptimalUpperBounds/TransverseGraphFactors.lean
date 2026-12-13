import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAlignedFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseGramBounds

/-! Spectral factorization along the affine minimizing graph of the
retained quadratic, on an enlarged disk in the transverse variable. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_quadratic_real (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    vertexTransverseQuadratic (vertexComplexJet c) (x : ℂ) (y : ℂ)=(vertexTransverseQuadratic c x y : ℝ) := by
  simp [vertexComplexJet,vertexTransverseQuadratic]

def transverseGraphPolynomial (c : ℕ → ℕ → ℝ) (α β margin : ℝ) (z : ℂ) : ℂ :=
  vertexTransverseQuadratic (vertexComplexJet c) z (transverseGraph (α : ℂ) β z)-(margin : ℂ)

theorem transverse_graph_real (c : ℕ → ℕ → ℝ) (α β margin x : ℝ) :
    transverseGraphPolynomial c α β margin (x : ℂ) =
      (vertexTransverseQuadratic c x (transverseGraph α β x)-margin : ℝ) := by
  rw [transverseGraphPolynomial,show transverseGraph (α : ℂ) β (x : ℂ)=(transverseGraph α β x : ℝ) by simp [transverseGraph],
    transverse_quadratic_real,ofReal_sub]

theorem transverse_graph_quadratic {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y w : α)
    (hw : 2*c 2 2*w= -(c 3 1*x+c 2 1)) :
    vertexTransverseQuadratic c x y=c 2 2*(y-w)^2+vertexTransverseQuadratic c x w := by
  unfold vertexTransverseQuadratic
  linear_combination (y-w)*hw

theorem transverse_graph_factors {c : ℕ → ℕ → ℝ} {D T R α β margin ρ : ℝ}
    (hD : 0 ≤ D) (hT : 1 ≤ T) (hR : 0 < R) (hRT : R ≤ T) (hcover : |α| *R+|β| ≤ T)
    (hmargin : 0 ≤ margin) (hmD : margin ≤ D) (hv : margin < vertexTransverseMinimum c T)
    (hc : ∀ i j, i+j ≤ 4 → |c i j| ≤ D) {g : TransverseLineGram c ρ margin}
    (col : TransverseAffineColumn g (-β)) :
    Nonempty (TransverseAlignedFactors (transverseGraphPolynomial c α β margin) R col.base (2*(6*D*T^2+D+1))) := by
  let f := transverseGraphPolynomial c α β margin
  let a := vertexComplexJet c
  let w (z : ℂ) := transverseGraph (α : ℂ) β z
  have hw (z : ℂ) (hz : ‖z‖ ≤ R) : ‖w z‖ ≤ T := by
    change ‖-((α : ℂ)*z+β)‖ ≤ T
    rw [norm_neg]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) le_rfl).trans hcover
  have hwr (x : ℝ) : w (x : ℂ)=(transverseGraph α β x : ℝ) := by simp [w,transverseGraph]
  apply transverse_aligned_factors hR col.base_pos
  · intro z _
    change AnalyticAt ℂ (fun x : ℂ ↦ vertexTransverseQuadratic a x (transverseGraph (α : ℂ) β x)-(margin : ℂ)) z
    dsimp only [vertexTransverseQuadratic,transverseGraph]
    repeat' first | exact analyticAt_id | exact analyticAt_const | apply AnalyticAt.add | apply AnalyticAt.mul |
      apply AnalyticAt.pow | apply AnalyticAt.sub | apply AnalyticAt.neg
  · intro x hx
    have H : |x| ≤ R := by simpa using (mem_ball_zero_iff.mp hx).le
    have hy := hw (x : ℂ) (by simpa using H)
    rw [hwr,norm_real,Real.norm_eq_abs] at hy
    have hpos := hv.le.trans (transverse_minimum_pointwise c (zero_le_one.trans hT) (H.trans hRT) hy)
    rw [transverse_graph_real]
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hpos,rfl⟩
  · intro z hz
    have H := mem_closedBall_zero_iff.mp hz
    have hq := transverse_complex_quadratic_bound (c := a) hT (H.trans hRT) (hw z H) hD
      (fun i j h ↦ by simpa [a,vertexComplexJet] using hc i j h)
    change ‖vertexTransverseQuadratic a z (w z)-(margin : ℂ)‖ ≤ _
    exact (norm_sub_le ..).trans (add_le_add hq (by rw [norm_real,Real.norm_of_nonneg hmargin]; exact hmD))
  · have hh := transverse_graph_real c α β margin 0
    simp only [ofReal_zero,transverseGraph,mul_zero,zero_add,vertexTransverseQuadratic,zero_pow,
      OfNat.ofNat_ne_zero,mul_zero,zero_mul,add_zero] at hh
    rw [col.base_sq]
    simpa [transverseGraphPolynomial,transverseAxisQuadratic,vertexTransverseQuadratic,transverseGraph,vertexComplexJet] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
