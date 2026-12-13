import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BlaschkeDivision
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Reconstruction on an annulus from the Cauchy transforms of its two
boundary circles. Each boundary norm controls its own transform. -/

noncomputable section
open Set Metric Complex Function
open scoped Real Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def boundaryCauchy (f : ℂ → ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0,R), (z-w)⁻¹ • f z

theorem boundaryCauchy_diff {f : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hf : CircleIntegrable f 0 R)
    {w : ℂ} (hw : ‖w‖ ≠ R) : DifferentiableAt ℂ (boundaryCauchy f R) w := by
  have hn : w ∉ sphere 0 |R| := by simpa [mem_sphere,dist_zero_right,abs_of_nonneg hR] using hw
  apply DifferentiableAt.const_mul
  exact (hasDerivAt_circleIntegral_sub_inv_smul hf hn).differentiableAt

theorem boundaryCauchy_bound {f : ℂ → ℂ} {R d M : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    {w : ℂ} (hsep : d ≤ |R-‖w‖|) (hf : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ M) :
    ‖boundaryCauchy f R w‖ ≤ R*(M/d) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR
  intro z hz
  have he : ‖z‖ = R := by simpa [mem_sphere,dist_zero_right] using hz
  have h := abs_norm_sub_norm_le z w
  rw [he] at h
  have hb := hsep.trans h
  rw [norm_smul,norm_inv,←div_eq_inv_mul]
  exact div_le_div₀ (by exact (norm_nonneg _).trans (hf z hz)) (hf z hz) hd hb

/-- Subtracting a function holomorphic through the inner disk preserves the exterior
Cauchy transform. This permits estimates in terms of just the error on its boundary. -/
theorem boundaryCauchy_sub_disk {f g : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : CircleIntegrable f 0 R) (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    {w : ℂ} (hw : R < ‖w‖) :
    boundaryCauchy (fun z ↦ f z - g z) R w = boundaryCauchy f R w := by
  let k (z : ℂ) := (z - w)⁻¹
  have hk (z : ℂ) (hz : z ∈ closedBall 0 R) : DifferentiableAt ℂ k z := by
    apply (differentiableAt_id.sub_const _).inv
    exact sub_ne_zero.mpr (fun he ↦ hw.not_ge (he ▸ mem_closedBall_zero_iff.mp hz))
  have hk' : ContinuousOn k (sphere 0 R) :=
    fun z hz ↦ (hk z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hf' : CircleIntegrable (fun z ↦ k z • f z) 0 R := by
    apply hf.fun_continuousOn_smul
    simpa [abs_of_nonneg hR] using hk'
  have hg' (z : ℂ) (hz : z ∈ closedBall 0 R) :
      DifferentiableAt ℂ (fun u ↦ k u • g u) z :=
    (hk z hz).smul (hg z hz).differentiableAt
  have hzero : (∮ z in C(0,R), k z • g z) = 0 :=
    circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
      (fun z hz ↦ (hg' z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ hg' z (ball_subset_closedBall hz.1))
  have hgi : CircleIntegrable (fun z ↦ k z • g z) 0 R :=
    (show ContinuousOn (fun z ↦ k z • g z) (sphere (0 : ℂ) R) from fun z hz ↦
      (hg' z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt).circleIntegrable hR
  unfold boundaryCauchy
  change _ • (∮ z in C(0,R), k z • (f z - g z)) = _
  simp_rw [smul_sub]
  rw [circleIntegral.integral_sub hf' hgi, hzero, sub_zero]

theorem annular_boundary_difference {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R \ ball 0 r))
    {w : ℂ} (hrw : r < ‖w‖) (hwR : ‖w‖ < R) :
    boundaryCauchy f R w-boundaryCauchy f r w = f w := by
  let S : Set ℂ := closedBall 0 R \ ball 0 r
  let C := (2*π*I : ℂ)
  have heR : r ≤ R := (hrw.trans hwR).le
  have hR : 0 < R := hr.trans_le heR
  have hc : ∀ z ∈ S, AnalyticAt ℂ (dslope f w) z := fun z hz ↦ analyticAt_dslope_disk (hf z hz)
  have hi := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr heR countable_empty
    (fun z hz ↦ (hc z hz).continuousAt.continuousWithinAt) (fun z hz ↦ (hc z ⟨ball_subset_closedBall hz.1.1,
      fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩).differentiableAt)
  have hk (t : ℝ) (ht : 0 ≤ t) (hwt : ‖w‖ ≠ t) (hs : sphere (0:ℂ) t ⊆ S) :
      (∮ z in C(0,t), dslope f w z) = (∮ z in C(0,t), (z-w)⁻¹ • f z) -
        (∮ z in C(0,t), (z-w)⁻¹) • f w := by
    have hne (z : ℂ) (hz : z ∈ sphere 0 t) : z ≠ w := fun he ↦ hwt (by simpa [he,mem_sphere,dist_zero_right] using hz)
    have hcont : ContinuousOn (fun z : ℂ ↦ (z-w)⁻¹) (sphere 0 t) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz ↦ sub_ne_zero.mpr (hne z hz))
    have h₁ : CircleIntegrable (fun z ↦ (z-w)⁻¹ • f z) 0 t :=
      (hcont.smul (hf.continuousOn.mono hs)).circleIntegrable ht
    have h₂ : CircleIntegrable (fun z ↦ (z-w)⁻¹ • f w) 0 t :=
      (hcont.smul continuousOn_const).circleIntegrable ht
    rw [←circleIntegral.integral_smul_const,←circleIntegral.integral_sub h₁ h₂]
    apply circleIntegral.integral_congr ht
    intro z hz
    change Function.update _ w _ z = _
    rw [update_of_ne (hne z hz),slope_def_module,smul_sub]
  have hinner (z : ℂ) (hz : ‖z‖ ≤ r) : z-w ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ lt_irrefl _ (h ▸ hz.trans_lt hrw))
  have hzero : (∮ z in C(0,r), (z-w)⁻¹) = 0 := by
    apply circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
    · exact (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz ↦ hinner z (mem_closedBall_zero_iff.mp hz))
    · intro z hz
      exact (differentiableAt_id.sub_const _).inv (hinner z (mem_ball_zero_iff.mp hz.1).le)
  have hout : sphere (0:ℂ) R ⊆ S := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa [mem_sphere] using hz
    exact ⟨sphere_subset_closedBall hz, fun hh ↦ (mem_ball_zero_iff.mp hh).not_ge (hz' ▸ heR)⟩
  have hin : sphere (0:ℂ) r ⊆ S := fun z hz ↦ ⟨closedBall_subset_closedBall heR (sphere_subset_closedBall hz),
    fun hh ↦ (mem_ball_zero_iff.mp hh).ne (by simpa [mem_sphere] using hz)⟩
  rw [hk R hR.le hwR.ne hout, hk r hr.le hrw.ne' hin,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.mpr hwR),hzero,zero_smul,sub_zero] at hi
  change C⁻¹ * _-C⁻¹ * _ = _
  have hn : C ≠ 0 := by dsimp [C]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  change _ - C*f w = _ at hi
  rw [←mul_sub,show (∮ z in C(0,R), (z-w)⁻¹ • f z)-(∮ z in C(0,r), (z-w)⁻¹ • f z) = C*f w by linear_combination hi,
    ←mul_assoc,inv_mul_cancel₀ hn,one_mul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
