import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledStationaryParabola
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryCurveBend

/-! The tangent, bend, Schur correction and physical fifth at the
actual hard-stationary point of a stopped flag. The soft direction
in all four identities is the same. -/

noncomputable section

open Set Metric Filter Complex Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_parabola_tensor_rows {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hsep : J*(P.r/a)^2 < min R (t/8)) (u : Fin 2 → ℝ) :
    ∃ s : FormalMultilinearSeries ℂ ℂ (Fin (1+h) → ℂ), HasFPowerSeriesAt (S.G ∘ physicalSoftLine u) s 0 ∧
      let x := ((0 : Fin 2 → ℂ),S.G 0)
      let ℓ := (realSlice u,s.coeff 1)
      let w := ((0 : Fin 2 → ℂ),s.coeff 2)
      let f := S.normalizedObjective
      let g := fderiv ℂ f
      let A := hardGradientEval (Fin 2 → ℂ) (1+h)
      A (fderiv ℂ g x ℓ)=0 ∧
        A (fderiv ℂ (fderiv ℂ g) x ℓ ℓ+(2:ℂ) • fderiv ℂ g x w)=0 ∧
        iteratedFDeriv ℝ 4 (realChartValue S.b) 0 (fun _ ↦ u)/24 =
          (iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 0)/24 +
           iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 1)/2 +
           iteratedFDeriv ℂ 2 f x (vertexAxes ℓ w 2 2)/2).re ∧
        iteratedFDeriv ℝ 5 (realChartValue S.b) 0 (fun _ ↦ u)/120 =
          (iteratedFDeriv ℂ 5 f x (vertexAxes ℓ w 5 0)/120 +
           iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 1)/6 +
           iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 2)/2).re := by
  let v := physicalSoftLine u
  let g := S.G ∘ v
  let Z (z : ℂ) := (v z,g z)
  let f := S.normalizedObjective
  let x := ((0 : Fin 2 → ℂ),S.G 0)
  let A := hardGradientEval (Fin 2 → ℂ) (1+h)
  obtain ⟨s,q,hs,hq,hcoef⟩ := sampled_stationary_parabola S hR ht hM hsep u
  let ℓ := (realSlice u,s.coeff 1)
  let w := ((0 : Fin 2 → ℂ),s.coeff 2)
  have hz : (0 : Fin 2 → ℂ) ∈ ball 0 t := mem_ball_self ht
  have hf : AnalyticAt ℂ f x := by
    apply (S.hard_estimates hR ht hM).1
    have H := S.graph_bound 0 hz
    simp only [norm_zero,add_zero] at H
    simpa [x,Prod.norm_def] using H.trans_lt hsep
  have hx : Z 0=x := by simp [Z,g,x]
  have hs₀ : s.coeff 0=S.G 0 := by
    simpa only [FormalMultilinearSeries.coeff,Function.comp_apply,map_zero] using hs.coeff_zero (1 : Fin 0 → ℂ)
  have hv : v 1=realSlice u := by simp [v,physicalSoftLine]
  have hZ : AnalyticAt ℂ Z 0 := (v.analyticAt 0).prod hs.analyticAt
  have hZ₁ (z : ℂ) (hg : DifferentiableAt ℂ g z) : deriv Z z=(realSlice u,deriv g z) := by
    simpa only [hv] using (v.hasFDerivAt.hasDerivAt.prodMk hg.hasDerivAt).deriv
  have hjet := curve_series_first_two hs
  have hℓ : deriv Z 0=ℓ := (hZ₁ 0 hs.analyticAt.differentiableAt).trans (congrArg (Prod.mk (realSlice u)) hjet.1)
  have hvel : deriv Z =ᶠ[𝓝 0] fun z ↦ (realSlice u,deriv g z) :=
    hs.analyticAt.eventually_analyticAt.mono fun z hz ↦ hZ₁ z hz.differentiableAt
  have hacc : deriv (deriv Z) 0=(2:ℂ) • w := by
    rw [hvel.deriv_eq]
    have H := ((hasDerivAt_const (0:ℂ) (realSlice u)).prodMk
      (show AnalyticAt ℂ g 0 from hs.analyticAt).deriv.differentiableAt.hasDerivAt).deriv
    change deriv (fun z ↦ (realSlice u,deriv g z)) 0 = (0,deriv (deriv g) 0) at H
    rw [H]
    apply Prod.ext
    · change (0 : Fin 2 → ℂ)=(2:ℂ) • 0
      rw [smul_zero]
    · exact hjet.2
  have hstat : (fun z ↦ A (fderiv ℂ f (Z z))) =ᶠ[𝓝 0] (fun _ ↦ 0) := by
    have hz' : v 0 ∈ ball 0 t := by simpa using hz
    filter_upwards [v.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds hz')] with z hzv
    exact S.graph_stationary _ hzv
  have H := stationary_functional_curve A hZ (hx.symm ▸ hf.fderiv) hstat
  dsimp only at H
  rw [hℓ,hacc,hx,map_smul] at H
  have he (z : ℂ) : (v z,graphParabola s z)=x+(z • ℓ+z^2 • w) := by
    apply Prod.ext
    · simp [v,physicalSoftLine,x,ℓ,w]
    · simp only [graphParabola,sum_range_succ,sum_range_zero,pow_zero,pow_one,one_smul,zero_add,hs₀,
        x,ℓ,w,Prod.snd_add,Prod.smul_snd]
      abel
  have hq' : HasFPowerSeriesAt (fun z ↦ f (x+(z • ℓ+z^2 • w))) q 0 := by
    simpa only [←he] using hq
  refine ⟨s,hs,H.1,H.2,?_,?_⟩
  · have H₄ := (hcoef 4 (by decide)).symm.trans (congrArg Complex.re (parabola_quartic_tensor hf hq'))
    simpa only [show (4:ℕ).factorial=24 by decide,Nat.cast_ofNat] using H₄
  · have H₅ := (hcoef 5 (by decide)).symm.trans (congrArg Complex.re (parabola_fifth_tensor hf hq'))
    simpa only [show (5:ℕ).factorial=120 by decide,Nat.cast_ofNat] using H₅

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
