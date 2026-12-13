import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AxisDivisionSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Constructions

/-! Jointly holomorphic divided differences along a single fiber coordinate. -/

noncomputable section

open Set Metric Filter Complex Finset
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def axisSlope (f : E × ℂ → ℂ) (u : E × ℂ) : ℂ := dslope (fun t ↦ f (u.1,t)) 0 u.2

theorem axisSlope_mul (f : E × ℂ → ℂ) (u : E × ℂ) :
    u.2 * axisSlope f u = f u - f (u.1,0) := by
  simpa [axisSlope, smul_eq_mul] using sub_smul_dslope (fun t : ℂ ↦ f (u.1,t)) 0 u.2

/-- At every point of the zero section the divided difference has a convergent
analytic germ in all variables. -/
theorem analytic_axisSlope_zero {f : E × ℂ → ℂ} {b : E} (hf : AnalyticAt ℂ f (b,0)) :
    AnalyticAt ℂ (axisSlope f) (b,0) := by
  obtain ⟨p,hp⟩ := hf
  let c : E × ℂ := (b,0)
  let q := axisDivisionSeries p
  have hq := q.hasFPowerSeriesOnBall (axisDivisionSeries_radius_pos p hp.radius_pos)
  let H (u : E × ℂ) := q.sum (u-c)
  have hc : AnalyticAt ℂ H c := by
    have hh : AnalyticAt ℂ q.sum (c-c) := by simpa using hq.analyticAt
    exact hh.comp (f := fun u : E × ℂ ↦ u-c) (analyticAt_id.sub analyticAt_const)
  have hid : ∀ᶠ u in 𝓝 c, u.2 * H u = f u - f (u.1,0) := by
    have h₁ := hp.eventually_hasSum_sub
    have hpr : Tendsto (zeroFiber E) (𝓝 c) (𝓝 c) := (zeroFiber E).continuous.continuousAt
    have h₂ := hpr.eventually hp.eventually_hasSum_sub
    have ht : Tendsto (fun u ↦ u-c) (𝓝 c) (𝓝 0) := by
      simpa only [id_eq, sub_self] using (continuousAt_id (x := c)).tendsto.sub_const c
    have h₃ := ht.eventually hq.eventually_hasSum
    filter_upwards [h₁, h₂, h₃] with u hu hv hq'
    let v := u-c
    have hhv : zeroFiber E u - c = zeroFiber E v := (map_sub (zeroFiber E) u c).symm
    rw [hhv] at hv
    have hzero : p 0 (fun _ ↦ u-(b,0)) = p 0 (fun _ ↦ zeroFiber E v) :=
      congrArg (p 0) (Subsingleton.elim _ _)
    have hsum := (hasSum_nat_add_iff' 1).mpr (hu.sub hv)
    simp only [sum_range_one, Pi.sub_apply, hzero, sub_self, sub_zero] at hsum
    have hs := (hq'.mul_left u.2)
    simp only [zero_add] at hs
    have he (n : ℕ) : u.2 * q n (fun _ ↦ u-c) =
        p (n+1) (fun _ ↦ u-c) - p (n+1) (fun _ ↦ zeroFiber E v) := by
      simpa only [v,c,Prod.snd_sub,sub_zero] using axisDivisionSeries_diag p n v
    have hs' : HasSum (fun n ↦ p (n+1) (fun _ ↦ u-c) - p (n+1) (fun _ ↦ zeroFiber E v))
        (u.2 * H u) := hs.congr_fun (fun n ↦ (he n).symm)
    exact hs'.unique hsum
  apply hc.congr
  symm
  filter_upwards [hc.eventually_analyticAt, hid.eventually_nhds] with u hu he
  by_cases h : u.2 = 0
  · obtain ⟨a,z⟩ := u
    change z = 0 at h
    subst z
    have hsub : Tendsto (fun t : ℂ ↦ (a,t)) (𝓝 0) (𝓝 (a,0)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have heq : (fun t : ℂ ↦ f (a,0) + t * H (a,t)) =ᶠ[𝓝 0] fun t ↦ f (a,t) := by
      filter_upwards [hsub.eventually he] with t ht
      change t * H (a,t) = f (a,t) - f (a,0) at ht
      linear_combination ht
    have hd := (hu.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasDerivAt
    have hh := ((hasDerivAt_const (0:ℂ) (f (a,0))).add ((hasDerivAt_id 0).mul hd)).congr_of_eventuallyEq heq.symm
    change dslope (fun t : ℂ ↦ f (a,t)) 0 0 = H (a,0)
    simpa [dslope_same] using hh.deriv
  · exact mul_left_cancel₀ h ((axisSlope_mul f u).trans he.self_of_nhds.symm)

theorem analytic_axisSlope {f : E × ℂ → ℂ} {u : E × ℂ}
    (hf : AnalyticAt ℂ f u) (hf₀ : AnalyticAt ℂ f (u.1,0)) :
    AnalyticAt ℂ (axisSlope f) u := by
  by_cases h : u.2 = 0
  · obtain ⟨a,z⟩ := u
    change z = 0 at h
    subst z
    exact analytic_axisSlope_zero hf
  · have H := (hf.sub (hf₀.comp (f := fun v : E × ℂ ↦ (v.1, (0 : ℂ))) (analyticAt_fst.prod analyticAt_const))).div analyticAt_snd h
    apply H.congr
    filter_upwards [continuous_snd.continuousAt (isOpen_ne.mem_nhds h)] with v hv
    exact ((eq_div_iff hv).mpr ((mul_comm ..).trans (axisSlope_mul f v))).symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
