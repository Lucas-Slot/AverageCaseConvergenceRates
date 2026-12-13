import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexBinaryChange
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RadialQuarticSlice
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHessianVolume

/-! The shallow real-well inequalities in the measured Taylor outputs.
At fixed quartic there are at most ten unit directions, and in each of
them the two free slope strips and three Hessian slots are explicit. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseOutputQuadratic (u : Fin 2 → ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let n := vertexNormal u
  (binaryFormChange 2 (n 0) (u 0) (n 1) (u 1)).mulVec q

def measuredTransverseMinimum (u : Fin 2 → ℝ) (q : BinaryJetBlocks) (R : ℝ) :=
  transverseOutputQuadratic u q.1 0+vertexTransverseOffset R (transverseOutputShape u q.2.1 q.2.2)

structure ShallowOutputWindows (q : BinaryJetBlocks) (g u : Fin 2 → ℝ) (D B τ : ℝ) : Prop where
  quartic_bound : ‖q.2.2‖ ≤ D
  unit : u 0^2+u 1^2=1
  nonradial : quarticSlopePoly q.2.2 ≠ 0
  stationary : quarticAngularDerivative q.2.2 (u 0) (u 1)=0
  depth : |binaryQuarticValue q.2.2 (u 0) (u 1)| ≤ B*τ^2
  pure_cubic : |binaryCubicValue q.2.1 (u 0) (u 1)| ≤ B*τ^2
  quadratic : transverseOutputQuadratic u q.1 ∈ transverseHessianWindow D ((B+1)*τ) (B*τ^2)
  weak_slope : |vertexDot u g| ≤ B*τ^2
  normal_slope : |vertexDot (vertexNormal u) g| ≤ (B+1)*τ

structure ShallowMeasuredRows (q : BinaryJetBlocks) (g u : Fin 2 → ℝ) (D B τ : ℝ) : Prop
    extends ShallowOutputWindows q g u D B τ where
  mixed_cubic : ∀ a b, (cubicHermiteMatrix (u 0) (u 1) a b).mulVec q.2.1 1=0

theorem ShallowOutputWindows.critical {q : BinaryJetBlocks} {g u : Fin 2 → ℝ} {D B τ : ℝ}
    (h : ShallowOutputWindows q g u D B τ) :
    u ∈ quarticCriticalAxes q.2.2 ∧ q.2.2 ∈ shallowCriticalQuartics D (B*τ^2) :=
  ⟨mem_quarticCriticalAxes h.nonradial h.unit h.stationary,h.quartic_bound,h.nonradial,u,h.unit,h.stationary,h.depth⟩

theorem vertex_gradient_dot (f : (Fin 2 → ℝ) → ℝ) (x v : Fin 2 → ℝ) :
    vertexDot v (slopeCoefficients f x)=fderiv ℝ f x v := by
  have he : v=v 0 • Pi.single 0 1+v 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [Pi.single_apply]
  conv_rhs => rw [he,map_add,map_smul,map_smul]
  rfl

theorem vertex_unit_rows (P : TaylorParent 2) {x : Fin 2 → ℝ} {D B τ κ : ℝ}
    (hx : ‖x‖ < (P.L : ℝ)) (hκ : 0 < κ) (hB : 0 ≤ B) (hτ : 0 < τ)
    (hd : ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (w : VertexWellDirection (realChartValue P.f) x κ) (ha : |w.depth| ≤ B*τ^2)
    (hm : vertexLineJetMass w.coeff ≤ B*τ^2) :
    let f := realChartValue P.f
    let u := wellAxis w.e w.s
    let q := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)
    ShallowMeasuredRows q (slopeCoefficients f x) u D B τ ∧
      |unitWellCoeff f x u 0 5| ≤ B*τ^2 ∧
      ∀ R, vertexTransverseMinimum (unitWellCoeff f x u) R=measuredTransverseMinimum u q R := by
  intro f u q
  let c := unitWellCoeff f x u
  have hf : AnalyticAt ℝ f x := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall
    (mem_ball_zero_iff.mpr (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have hu := wellAxis_unit w.unit w.s
  obtain ⟨hu₁,hn₁⟩ := vertexFrame_norm hu
  obtain ⟨b,hbe,hbs,hbc,hba,hbm⟩ := vertex_unit_well P hx hκ w
  change b.coeff=c at hbc
  have hcrit := vertex_well_critical_axis P hx b.e b.s (by linarith only [hκ] : 0 ≤ κ/4)
    b.mixed_cubic b.stationary b.curvature
  have h₄ : b.coeff 0 4=b.depth := hcrit.depth
  rw [hbc] at h₄
  have hmass : vertexLineJetMass c ≤ B*τ^2 := by rw [← hbc]; exact hbm.trans hm
  obtain ⟨hweak,hn,hmix⟩ := vertex_shallow_axis_windows hB hτ h₄ (hba.trans ha) hmass
  have h₂ : |c 2 0| ≤ D :=
    ((norm_le_pi_norm (vertexJets f u (vertexNormal u) 2 x) (2 : Fin 3)).trans
      (vertexRows_norm hu₁ hn₁ _)).trans (hd 2 (by decide))
  have hs : quarticAngularDerivative q.2.2 (u 0) (u 1)=0 := by
    rw [wellAxis_quartic_stationarity hf w.e w.s,w.stationary,mul_zero]
  have hnon : quarticSlopePoly q.2.2 ≠ 0 := by
    intro hz
    let p := vertexJets f w.e (vertexNormal w.e) 4 x
    have H : angularQuarticSlope p=fun _ ↦ 0 := by
      funext s
      have hh := wellAxis_quartic_stationarity hf w.e s
      change quarticAngularDerivative q.2.2 _ _=(_ : ℝ)^4*angularQuarticSlope p s at hh
      rw [angular_derivative_zero_of_poly hz] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
    have h := angularQuarticSlope_deriv p w.s
    rw [H] at h
    have h' := h.unique (hasDerivAt_const w.s (0:ℝ))
    have hh : κ ≤ angularQuarticCurvature p w.s := w.curvature
    linarith only [hh,hκ,h']
  have hq₄ : binaryQuarticValue q.2.2 (u 0) (u 1)=c 0 4 := by
    have H := vertex_output_quartic hf u (vertexNormal u) 1 0
    simpa [q,binaryQuarticValue,c,unitWellCoeff] using H.symm
  have hq₃ : binaryCubicValue q.2.1 (u 0) (u 1)=c 0 3 := by
    have H := vertex_output_cubic hf u (vertexNormal u) 1 0
    simpa [q,binaryCubicValue,c,unitWellCoeff] using H.symm
  have hQ : ‖q.2.2‖ ≤ D := by
    dsimp only [q]
    rw [vertex_output_rows]
    exact (vertexRows_norm (by simp [Pi.norm_single]) (by simp [Pi.norm_single]) _).trans (hd 4 (by decide))
  have hout (R : ℝ) := vertex_transverse_output hf u R
  obtain ⟨h₀,h₁,h₂',_,_⟩ := hout 0
  have hsl : vertexDot u (slopeCoefficients f x)=c 0 1 := by
    rw [vertex_gradient_dot]
    simp [c,unitWellCoeff,vertexJets,vertexRows,vertexAxes,iteratedFDeriv_one_apply]
  have hsn : vertexDot (vertexNormal u) (slopeCoefficients f x)=c 1 0 := by
    rw [vertex_gradient_dot]
    simp [c,unitWellCoeff,vertexJets,vertexRows,vertexAxes,iteratedFDeriv_one_apply]
  refine ⟨⟨⟨hQ,hu,hnon,hs,hq₄ ▸ hweak 4 (by decide),hq₃ ▸ hweak 3 (by decide),?_,
    hsl ▸ hweak 1 (by decide),hsn ▸ hn⟩,?_⟩,hweak 5 (by decide),fun R ↦ (hout R).2.2.2.2⟩
  · apply (transverse_hessian_window_iff ..).mpr
    change transverseOutputQuadratic u q.1 0=c 2 0 at h₀
    change transverseOutputQuadratic u q.1 1=c 1 1 at h₁
    change transverseOutputQuadratic u q.1 2=c 0 2 at h₂'
    rw [h₀,h₁,h₂']
    exact ⟨h₂,hmix,hweak 2 (by decide)⟩
  · intro l m
    have H := wellAxis_mixed_cubic hf w.e w.s l m
    have hh : mixedCubicAtSlope (vertexJets f w.e (vertexNormal w.e) 3 x) w.s=0 := w.mixed_cubic
    simpa only [hh,mul_zero] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
