import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParabolaGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHardEstimates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSplitCoordinates

/-! The parabola on a true stopped flag, in an arbitrary physical soft direction.
Its coefficients through order five are the ordinary Taylor coefficients of
the sampled stationary value. -/

noncomputable section

open Set Metric Filter Finset Complex
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem hard_fiber_derivative_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E × (Fin n → ℂ) → ℂ} {x : E} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f (x,y)) (hs : fiberGradient f (x,y)=0) :
    fderiv ℂ (fun w : Fin n → ℂ ↦ f (x,y+w)) 0=0 := by
  let L := ContinuousLinearMap.inr ℂ E (Fin n → ℂ)
  have he : HasFDerivAt (fun w : Fin n → ℂ ↦ (x,y+w)) L 0 := by
    simpa [L] using (ContinuousLinearMap.inr ℂ E (Fin n → ℂ)).hasFDerivAt.const_add (x,y)
  have hf' : HasFDerivAt f (fderiv ℂ f (x,y)) (x,y+(0 : Fin n → ℂ)) := by simpa using hf.hasFDerivAt
  have hd := (hf'.comp 0 he).fderiv
  change fderiv ℂ (f ∘ fun w : Fin n → ℂ ↦ (x,y+w)) 0=0
  rw [hd]
  apply ContinuousLinearMap.ext
  intro w
  have hw : w=∑ i, w i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  have hsing (i : Fin n) : ((fderiv ℂ f (x,y)).comp L) (Pi.single i (1:ℂ))=0 := congrFun hs i
  rw [hw,map_sum]
  simp [map_smul,hsing]

def physicalSoftLine (u : Fin 2 → ℝ) : ℂ →L[ℂ] (Fin 2 → ℂ) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (realSlice u)

theorem sampled_stationary_parabola {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hsep : J*(P.r/a)^2 < min R (t/8)) (u : Fin 2 → ℝ) :
    let v := physicalSoftLine u
    ∃ (s : FormalMultilinearSeries ℂ ℂ (Fin (1+h) → ℂ)) (q : FormalMultilinearSeries ℂ ℂ ℂ),
      HasFPowerSeriesAt (S.G ∘ v) s 0 ∧
      HasFPowerSeriesAt (fun z ↦ S.normalizedObjective (v z,graphParabola s z)) q 0 ∧
      ∀ k ≤ 5, (q.coeff k).re = iteratedFDeriv ℝ k (realChartValue S.b) 0 (fun _ ↦ u)/(k.factorial:ℝ) := by
  intro v
  let g := S.G ∘ v
  have hz : (0 : Fin 2 → ℂ) ∈ ball 0 t := mem_ball_self ht
  have hg : AnalyticAt ℂ g 0 := (by simpa using S.graph_analytic 0 hz : AnalyticAt ℂ S.G (v 0)).comp (v.analyticAt 0)
  obtain ⟨s,hs⟩ := hg
  let Z (z : ℂ) := (v z,g z)
  have hZ : AnalyticAt ℂ Z 0 := (v.analyticAt 0).prod hs.analyticAt
  have h0 : Z 0 ∈ ball 0 (min R (t/8)) := by
    have H := S.graph_bound 0 hz
    simp only [norm_zero,add_zero] at H
    simpa [Z,g,Prod.norm_def] using H.trans_lt hsep
  have hA := (S.hard_estimates hR ht hM).1
  have hpair : AnalyticAt ℂ (fun z : ℂ × (Fin (1+h) → ℂ) ↦ S.normalizedObjective (v z.1,g z.1+z.2)) 0 := by
    apply AnalyticAt.comp (g := S.normalizedObjective) (f := fun z : ℂ × (Fin (1+h) → ℂ) ↦ (v z.1,g z.1+z.2))
    · simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using hA (Z 0) h0
    · have hfst : AnalyticAt ℂ (Prod.fst : ℂ × (Fin (1+h) → ℂ) → ℂ) 0 := analyticAt_fst
      have hgo : AnalyticAt ℂ g ((0 : ℂ × (Fin (1+h) → ℂ)).1) := hs.analyticAt
      exact ((v.analyticAt _).comp hfst).prod ((hgo.comp hfst).add analyticAt_snd)
  have hstat : ∀ᶠ z in 𝓝 (0:ℂ), fderiv ℂ (fun w ↦ S.normalizedObjective (v z,g z+w)) 0=0 := by
    have hv : v 0 ∈ ball 0 t := by simpa using hz
    filter_upwards [v.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds hv),
      hZ.continuousAt.eventually_mem (isOpen_ball.mem_nhds h0)] with z hvz hzZ
    exact hard_fiber_derivative_zero (hA (Z z) hzZ).differentiableAt (S.graph_stationary _ hvz)
  have hs₀ : graphParabola s 0=g 0 := by
    have he := hs.coeff_zero (fun _ ↦ (1:ℂ))
    change s.coeff 0=g 0 at he
    simpa only [graphParabola,sum_range_succ,sum_range_zero,zero_add,pow_zero,one_smul,
      Nat.reduceAdd,zero_pow (by decide : 1 ≠ 0),zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero] using he
  have hpoly : AnalyticAt ℂ (graphParabola s) 0 := by
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ (analyticAt_id.pow i).smul analyticAt_const
  have hq : AnalyticAt ℂ (fun z ↦ S.normalizedObjective (v z,graphParabola s z)) 0 := by
    apply AnalyticAt.comp (g := S.normalizedObjective) (f := fun z ↦ (v z,graphParabola s z))
    · simpa only [hs₀] using hA (Z 0) h0
    · exact (v.analyticAt 0).prod hpoly
  obtain ⟨q,hq⟩ := hq
  obtain ⟨p,hp⟩ := S.analytic_section 0 hz
  let ps := p.compContinuousLinearMap v
  have hps : HasFPowerSeriesAt (S.b ∘ v) ps 0 :=
    (show HasFPowerSeriesAt S.b p (v 0) by simpa using hp).compContinuousLinearMap
  have hvb : S.b ∘ v = fun z ↦ S.normalizedObjective (v z,g z) := funext fun z ↦ S.section_value _
  refine ⟨s,q,hs,hq,fun k hk ↦ ?_⟩
  have H := stationary_parabola_germ (F := fun z w ↦ S.normalizedObjective (v z,w)) hs hpair hstat
    (p := ps) (hvb ▸ hps) hq hk
  rw [←H]
  apply (eq_div_iff (by positivity)).mpr
  have hr := realSlice_tensor (k := k) isOpen_ball S.analytic_section (0 : Fin 2 → ℝ)
    (by simpa only [mem_ball_zero_iff,norm_realSlice_eq,norm_zero] using ht) (fun _ ↦ u)
  change _ = iteratedFDeriv ℝ k (fun y ↦ (S.b (realSlice y)).re) 0 (fun _ ↦ u)
  rw [hr]
  obtain ⟨ρ,hpρ⟩ := hp
  have hz₀ : realSlice (0 : Fin 2 → ℝ)=0 := by ext i; simp [realSlice]
  rw [hz₀]
  have Hk := congrArg Complex.re (hpρ.factorial_smul (realSlice u) k)
  simpa [ps,FormalMultilinearSeries.coeff,FormalMultilinearSeries.compContinuousLinearMap,v,physicalSoftLine,
    nsmul_eq_mul,mul_comm,realSlice] using Hk

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
