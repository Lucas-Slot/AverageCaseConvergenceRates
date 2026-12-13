import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedSplitPoint
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartLinearError

/-! The holomorphic physical graph of an actual split, with the exact
residual identity and a quadratic bound on its deviation from its tangent. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ReductionLink.complexGraph {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (z : Fin n → ℂ) :=
  (l.S:ℂ)*l.reduction.graph (((l.S⁻¹:ℝ):ℂ) • z)

def ReductionLink.complexLift {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (z : Fin n → ℂ) := rotatedSplitChart l.rotation (z,l.complexGraph z)

theorem ReductionLink.complexGraph_spec {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {z : Fin n → ℂ} (hz : ‖z‖ < l.S*l.ρ) :
    AnalyticAt ℂ l.complexGraph z ∧ ‖l.complexGraph z‖ ≤ l.S ∧ P.f (l.complexLift z)=T.f z := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  let v := ((l.S⁻¹:ℝ):ℂ) • z
  have hv : v ∈ ball 0 l.ρ := by
    rw [mem_ball_zero_iff,show ‖v‖=l.S⁻¹*‖z‖ by simp [v,norm_smul,Real.norm_of_nonneg hS.le],
      ← div_eq_inv_mul,div_lt_iff₀ hS]
    linarith only [hz]
  have h := l.reduction.spec v hv
  have he : l.complexLift z=(l.S:ℂ) • rotatedSplitChart l.rotation (v,l.reduction.graph v) := by
    change rotatedSplitChart l.rotation (z,l.complexGraph z)=_
    rw [← map_smul]
    apply congrArg (rotatedSplitChart l.rotation)
    apply Prod.ext
    · change z=(l.S:ℂ) • (((l.S⁻¹:ℝ):ℂ) • z)
      simp [smul_smul,hS.ne']
    · rfl
  refine ⟨analyticAt_const.mul (h.2.2.1.comp (f := fun z : Fin n → ℂ ↦ ((l.S⁻¹:ℝ):ℂ) • z) (by fun_prop)),?_,?_⟩
  · rw [complexGraph,norm_mul,Complex.norm_real,Real.norm_of_nonneg hS.le]
    exact mul_le_of_le_one_right hS.le (h.1.trans (by linarith [l.outer_le]))
  · rw [he,l.child_function,physicalResidual]
    change _ = (l.S:ℂ)^4*l.reduction.residual v
    rw [h.2.2.2.2.2.1]
    simp [normalizedResidual,Complex.real_smul,hS.ne']

theorem ReductionLink.complexLift_real {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c) {x : Fin n → ℝ}
    (hx : ‖x‖ < l.S*l.ρ) : l.complexLift (realSlice x)=realSlice (l.liftPoint x) := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have he : ((l.S⁻¹:ℝ):ℂ) • realSlice x=realSlice (l.S⁻¹ • x) := by ext i; simp [realSlice,smul_eq_mul]
  have h := (linkGraph_control l hl hc hx).2.2
  have hgraph : l.complexGraph (realSlice x)=(linkGraph l x:ℂ) := by
    rw [complexGraph,he,← h,Complex.ofReal_div]
    field_simp [hS.ne']
  rw [complexLift,hgraph,realSplitChart_complex]
  rfl

theorem ReductionLink.complexGraph_linear_error {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x v : Fin n → ℂ} (hx : ‖x‖ ≤ (T.L:ℝ)) (hv : ‖v‖ ≤ l.S*l.ρ/8) :
    ‖l.complexGraph (x+v)-l.complexGraph x‖ ≤ (8/c)*‖v‖ ∧
    ‖l.complexGraph (x+v)-(l.complexGraph x+fderiv ℂ l.complexGraph x v)‖ ≤
      (32/(l.S*c^2))*‖v‖^2 := by
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hSρ := mul_pos hS hρ
  rw [l.child_radius] at hx
  let R : NNReal := ⟨l.S*l.ρ/4,by positivity⟩
  have hR : 0 < R := by change 0 < l.S*l.ρ/4; positivity
  have hR' : (R:ℝ)=l.S*l.ρ/4 := rfl
  have hmap (z : Fin n → ℂ) (hz : z ∈ closedBall 0 R) : ‖x+z‖ < l.S*l.ρ := by
    linarith only [norm_add_le x z,hx,mem_closedBall_zero_iff.mp hz,hR',hSρ]
  let g (z : Fin n → ℂ) := l.complexGraph (x+z)
  have hg (z : Fin n → ℂ) (hz : z ∈ closedBall 0 R) : AnalyticAt ℂ g z :=
    (l.complexGraph_spec hl hc (hmap z hz)).1.comp (analyticAt_const.add analyticAt_id)
  have hb (z : Fin n → ℂ) (hz : z ∈ closedBall 0 R) : ‖g z‖ ≤ l.S :=
    (l.complexGraph_spec hl hc (hmap z hz)).2.1
  have hD : fderiv ℂ g 0=fderiv ℂ l.complexGraph x := by
    have H := (l.complexGraph_spec hl hc (hmap 0 (mem_closedBall_self R.coe_nonneg))).1
    have he := H.differentiableAt.hasFDerivAt.comp (0 : Fin n → ℂ) ((hasFDerivAt_id (0 : Fin n → ℂ)).const_add x)
    simpa only [g,Function.comp_def,add_zero,ContinuousLinearMap.comp_id] using he.fderiv
  have h := chart_linear_error hR hg hb v (by rw [hR']; linarith only [hv])
  simp only [hD,g,add_zero] at h
  have h₁ := chart_variation (by positivity : 0 < l.S*l.ρ/4)
    (fun z hz ↦ (l.complexGraph_spec hl hc (mem_ball_zero_iff.mp hz)).1)
    (fun z hz ↦ (l.complexGraph_spec hl hc (mem_ball_zero_iff.mp hz)).2.1)
    (x := x) (y := x+v) (mem_ball_zero_iff.mpr (by linarith only [hx,hSρ]))
    (mem_ball_zero_iff.mpr (by linarith only [norm_add_le x v,hx,hv,hSρ]))
  rw [add_sub_cancel_left] at h₁
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)),h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  · calc _ = 8/l.ρ := by field_simp <;> norm_num
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hc hl.1
  · rw [hR']
    calc _ = 32/(l.S*l.ρ^2) := by field_simp <;> ring
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
           (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hl.1 2) hS.le)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
