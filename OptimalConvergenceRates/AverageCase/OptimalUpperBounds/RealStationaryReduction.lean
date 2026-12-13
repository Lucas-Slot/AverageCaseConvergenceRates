import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSplitCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryGraphJets
import Mathlib.Analysis.Complex.RealDeriv

/-! The physical graph supplied by a curvature split satisfies the real
stationarity equations used to transport gradient, Hessian and cubic tensors. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem normalized_real_split {n : ℕ} (f : (Fin (n+1) → ℂ) → ℂ) {S : ℝ} (hS : 0 < S)
    (Q : RealRotation (n+1)) (t : ℝ) (x : Fin n → ℝ) :
    S^4*(normalizedResidual f S (rotatedSplitChart Q (realSlice (S⁻¹ • x),((t/S : ℝ):ℂ)))).re =
      realChartValue f (realSplitChart Q (t,x)) := by
  have he : (realSlice (S⁻¹ • x),((t/S:ℝ):ℂ)) = ((S⁻¹:ℝ):ℂ) • (realSlice x,(t:ℂ)) := by
    apply Prod.ext
    · funext i; simp [realSlice,smul_eq_mul]
    · simp [div_eq_mul_inv,smul_eq_mul,mul_comm]
  rw [normalizedResidual,he,map_smul,smul_smul,show (S:ℂ)*((S⁻¹:ℝ):ℂ) = 1 by simp [hS.ne'],
    one_smul,realSplitChart_complex,Complex.real_smul,Complex.mul_re]
  simp only [ofReal_re,ofReal_im,zero_mul,sub_zero,realChartValue]
  field_simp

theorem link_real_stationary {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) :
    let F := realChartValue P.f ∘ realSplitChart l.rotation
    let Z := stationaryEmbedding (linkGraph l)
    F (Z x) = realChartValue T.f x ∧ AnalyticAt ℝ F (Z x) ∧
    ∀ a : ℝ, fderiv ℝ F (Z x) (a,0) = 0 := by
  intro F Z
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hR := hρ.trans_le l.inner_le
  let t := linkGraph l x
  let w := realSlice (l.S⁻¹ • x)
  let g := normalizedResidual P.f l.S ∘ rotatedSplitChart l.rotation
  have hw : w ∈ ball 0 l.ρ := by
    rw [mem_ball_zero_iff,show ‖w‖ = _ from norm_realSlice_eq _,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ < l.S⁻¹*(l.S*l.ρ) := mul_lt_mul_of_pos_left hx (inv_pos.mpr hS)
         _ = _ := by field_simp
  have H := l.reduction.spec w hw
  obtain ⟨_,ht,hg⟩ := linkGraph_control l hl hc hx
  have hwt : (l.reduction.graph w) ∈ ball 0 (l.R/4) := mem_ball_zero_iff.mpr (H.1.trans_lt (by linarith))
  have hid (y : ℝ) : l.S^4*(g (w,((y/l.S:ℝ):ℂ))).re = F (y,x) :=
    normalized_real_split P.f hS l.rotation y x
  have hfy : ‖(t,x)‖ ≤ l.S :=
    max_le (ht.trans (mul_le_of_le_one_right hS.le (by linarith [l.outer_le])))
      (hx.le.trans (mul_le_of_le_one_right hS.le (by linarith [l.inner_le,l.outer_le])))
  have haf : AnalyticAt ℝ F (Z x) := by
    apply (analytic_realChartValue (P.family.analytic _ _)).comp ((realSplitChart l.rotation).analyticAt (Z x))
    rw [mem_closedBall_zero_iff,norm_realSlice_eq]
    have H' := realSplitChart_norm l.rotation (t,x)
    change ‖realSplitChart l.rotation (t,x)‖ ≤ _
    linarith [l.scale_le,P.L.coe_nonneg]
  refine ⟨?_,haf,?_⟩
  · have H' := hid t
    rw [hg] at H'
    change _ = F (Z x) at H'
    rw [← H',l.child_function,realChartValue,physicalResidual,← Complex.ofReal_pow,mul_re]
    simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
    have harg : ((l.S⁻¹:ℝ):ℂ) • realSlice x = w := by ext i <;> simp [w,realSlice,smul_eq_mul]
    rw [harg,H.2.2.2.2.2.1]
  · have hga : AnalyticAt ℂ (fun z ↦ g (w,z)) (l.reduction.graph w) := by
      have hh := H.2.2.2.2.2.2.2.2.2 _ hwt
      have he : (fun z ↦ l.reduction.residual w + l.reduction.factor (w,z)^2) =ᶠ[𝓝 (l.reduction.graph w)]
          fun z ↦ g (w,z) := by
        filter_upwards [isOpen_ball.mem_nhds hwt] with z hz
        exact (H.2.2.2.2.2.2.2.2.2 z hz).2.1.symm
      exact (analyticAt_const.add ((hh.1.comp (f := fun z : ℂ ↦ (w,z)) (analyticAt_const.prod analyticAt_id)).pow 2)).congr he
    have hz : HasDerivAt (fun z : ℂ ↦ g (w,z)) 0 ((t/l.S : ℝ):ℂ) := by
      rw [hg,← H.2.1]
      exact hga.differentiableAt.hasDerivAt
    have hs := hz.real_of_complex.comp t ((hasDerivAt_id t).div_const l.S)
    have hd : HasDerivAt (fun y : ℝ ↦ F (y,x)) 0 t := by
      have hh := hs.const_mul (l.S^4)
      convert hh using 1
      · funext y; exact (hid y).symm
      · simp
    have hpair := haf.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have h₁ : fderiv ℝ F (Z x) (1,0) = 0 := hpair.unique hd
    intro a
    have he : (a,(0:Fin n → ℝ)) = a • (1,(0:Fin n → ℝ)) := by simp
    rw [he,map_smul,h₁,smul_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
