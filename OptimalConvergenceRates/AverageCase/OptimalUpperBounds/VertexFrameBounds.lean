import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexSecondRectangle
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseSlope

/-! Bounded Taylor data in the first rectangle. The value and line estimates
from that rectangle provide the bootstrap bounds for the second pencil test. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexFrameBounds {P : TaylorParent 2} (v : VertexTestFrame P) (t τ M : ℝ) : Prop where
  one_le : 1 ≤ M
  amplitude : v.a ≤ M
  width : v.rectangleWidth ≤ M
  coefficients : ∀ i j, i+j ≤ 5 → |v.coeff i j| ≤ M
  budget_le : t ≤ M
  weak_quartic : |v.coeff 0 4| ≤ t
  parent : 2*P.K/(P.L : ℝ)^2 ≤ t
  ratio : τ^2 ≤ t
  mixed_cubic : |v.coeff 1 2| ≤ τ
  mixed_quartic : |v.coeff 1 3| ≤ τ
  mixed_fifth : ∀ i < 5, |v.coeff (i+1) (4-i)| ≤ τ

def vertexBootstrapConstant (M L : ℝ) := 1+8*M+L+16*M*(L+4096)

theorem VertexFrameBounds.weak_mass {P : TaylorParent 2} {v : VertexTestFrame P} {t τ M : ℝ}
    (h : VertexFrameBounds v t τ M) :
    vertexWeakMass v.coeff t ≤ 4*M := by
  have hh := max_le (h.coefficients 0 2 (by decide)) h.budget_le
  unfold vertexWeakMass
  linarith only [hh,h.coefficients 0 1 (by decide),h.coefficients 0 3 (by decide),h.coefficients 0 5 (by decide)]

theorem VertexFrameBounds.depth_data {P : TaylorParent 2} {v w : VertexTestFrame P} {t τ M L : ℝ}
    (h : VertexFrameBounds v t τ M) (hL : 0 ≤ L)
    (hp : w.p = v.p) (ha : w.a=v.a) (hγ : w.γ ≤ 1) (hwidth : w.γ*w.T=v.rectangleWidth)
    (hfirst : v.neck^2+v.coeff 0 0+(|v.coeff 0 1|+|v.coeff 0 3|+|v.coeff 0 5|) ≤ L*max |v.coeff 0 2| t) :
    VertexDepthData w t τ (max |w.coeff 0 2| t) (vertexBootstrapConstant M L) := by
  let c := v.coeff
  let B := max |c 0 2| t
  let D := vertexBootstrapConstant M L
  have hM := zero_le_one.trans h.one_le
  have hB := (abs_nonneg _).trans (le_max_left |c 0 2| t)
  have htB := le_max_right |c 0 2| t
  have hBD : B ≤ M := max_le (h.coefficients 0 2 (by decide)) h.budget_le
  have hm := v.constant_nonnegative
  have hcn : 0 ≤ 16*M*(L+4096) := by positivity
  have hD₁ : 1 ≤ D := by dsimp [D,vertexBootstrapConstant]; linarith only [hM,hL,hcn]
  have hMD : M ≤ D := by dsimp [D,vertexBootstrapConstant]; linarith only [hM,hL,hcn]
  have h₄D : 4*M ≤ D := by dsimp [D,vertexBootstrapConstant]; linarith only [hM,hL,hcn]
  have hLD : L ≤ D := by dsimp [D,vertexBootstrapConstant]; linarith only [hM,hcn]
  have hND : 16*M*(L+4096) ≤ D := by dsimp [D,vertexBootstrapConstant]; linarith only [hM,hL]
  have hLo := mul_le_mul_of_nonneg_right hLD hB
  have hA : |v.coeff 0 0| ≤ L*B := by
    rw [abs_of_nonneg hm]
    linarith only [hfirst,sq_nonneg v.neck,abs_nonneg (v.coeff 0 1),abs_nonneg (v.coeff 0 3),
      abs_nonneg (v.coeff 0 5)]
  have hN := vertex_parent_transverse_slope v h.parent h.one_le (fun i _ hi ↦ h.coefficients i 0 (by omega))
  have hS : v.coeff 0 0+4096*t ≤ (L+4096)*B := by
    rw [abs_of_nonneg hm] at hA
    linarith only [hA,htB]
  have hc : w.coeff = v.coeff := congrArg vertexJetCoeff hp
  have hs : w.shift = v.shift := by change vertexShearOffset _ _ = _; rw [ha,hc]
  have hd : w.slope = v.slope := by change vertexShearSlope _ _ = _; rw [ha,hc]
  have hn : w.neck = v.neck := by change vertexNeck _ _ = _; rw [ha,hc]
  refine ⟨hD₁,hγ,hwidth.le.trans (h.width.trans hMD),ha ▸ h.amplitude.trans hMD,?_,le_max_left ..,
    ?_,?_,?_,?_,?_,?_,h.parent,h.ratio,?_,?_,?_⟩
  · rw [hs,hd]
    apply le_trans _ (h.width.trans hMD)
    dsimp [VertexTestFrame.rectangleWidth]; linarith
  · simpa only [hc] using hBD.trans hMD
  · rw [hc]
    apply le_trans _ h₄D
    unfold vertexHighMass
    linarith only [h.coefficients 0 3 (by decide),h.coefficients 0 4 (by decide),
      h.coefficients 0 5 (by decide),h.budget_le]
  · rw [hc]
    apply le_trans _ hLo
    linarith only [hfirst,sq_nonneg v.neck,hm,abs_nonneg (v.coeff 0 3),abs_nonneg (v.coeff 0 5)]
  · simpa only [hc] using hA.trans hLo
  · rw [hc]
    apply hN.trans
    have H := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 16*M)
    apply H.trans
    exact (by ring : 16*M*((L+4096)*B) = (16*M*(L+4096))*B).le.trans (mul_le_mul_of_nonneg_right hND hB)
  · rw [hc,hn]
    apply le_trans _ hLo
    linarith only [hfirst,hm,abs_nonneg (v.coeff 0 1),abs_nonneg (v.coeff 0 3),abs_nonneg (v.coeff 0 5)]
  · simpa only [hc] using h.mixed_cubic
  · simpa only [hc] using h.mixed_quartic
  · simpa only [hc] using h.mixed_fifth

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
