import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMeasuredRadialWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNearbyCenterGrowth

/-! The radial scale of a measured elliptic center gives the Taylor, slope,
and failed-growth events on the fine grids used by the Gaussian mean. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem prepared_of_profile {f ψ : (Fin 2 → ℝ) → ℝ} {D K τ U P ℓ : ℝ} {x₀ x : Fin 2 → ℝ}
    (bin : EllipticRadialBin) (frame : EllipticCubicFrame D)
    (hℓ : 0 < ℓ) (he : f=microProfile ψ x₀ ℓ) (hx : ‖x‖ ≤ P) (ha : AnalyticAt ℝ f x)
    (hf : ∀ v ∈ tiltSamplingDisk (K*U), ContinuousAt f (x+WithLp.ofLp v))
    (hs : ‖WithLp.toLp 2 (slopeCoefficients (fun y ↦ f (x+y)) 0)‖ < bin.slopeRadius K τ U)
    (hbad : ¬HasQuadraticGrowth (fun v ↦ f (x+WithLp.ofLp v)) (tiltSamplingDisk (K*U)) (K*τ*U^3) 0)
    (hrow : ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      ellipticMeasuredRows f z ∈ bin.window frame K τ U Δ) :
    bin.preparedCenter frame K τ U P ℓ x₀ ψ := by
  have shift (z : Fin 2 → ℝ) : microProfile ψ (x₀+ℓ • z) ℓ = fun y ↦ f (z+y) := by
    funext y; rw [he]; simp [microProfile,smul_add,add_assoc]
  have slope (z : Fin 2 → ℝ) : slopeCoefficients (fun y ↦ f (z+y)) 0=slopeCoefficients f z := by
    funext i; simp only [slopeCoefficients,fderiv_comp_add_left,add_zero]
  have hc : ContinuousAt (slopeCoefficients f) x := by
    apply continuousAt_pi.mpr
    intro i
    exact ((ha.contDiffAt (n := 2)).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hs' := (((PiLp.continuous_toLp 2 _).continuousAt.comp hc).norm).eventually_lt_const (slope x ▸ hs)
  have hg := eventually_failed_quadratic_growth (F:=fun z v ↦ f (z+WithLp.ofLp v))
    (tiltSamplingDisk_compact (K*U)) (x:=x) (κ:=K*τ*U^3) (by
      intro v hv
      exact (hf v hv).comp (f:=fun p : (Fin 2 → ℝ) × TiltPlane ↦ p.1+WithLp.ofLp p.2)
        (continuous_fst.add ((PiLp.continuous_ofLp ..).comp continuous_snd)).continuousAt) hbad
  obtain ⟨ε,hε,hwin⟩ := hrow
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hs'.and hg)
  refine ⟨x,hx,min ε (δ/2),lt_min hε (half_pos hδ),?_⟩
  intro Δ hΔ hbound z hz
  have hdist : dist z x < δ := by rw [dist_comm,dist_eq_norm]; linarith only [hz,hbound.trans (min_le_right ..),hδ]
  obtain ⟨hnear,hfail⟩ := hd hdist
  have hw := hwin Δ hΔ (hbound.trans (min_le_left ..)) z hz
  have hm := elliptic_measured_micro_recenter ψ x₀ z hℓ
  rw [←he] at hm
  refine ⟨?_,?_,?_⟩
  · change ellipticMeasuredRows (microProfile ψ (x₀+ℓ • z) ℓ) 0 ∈ _
    rw [hm]; exact hw
  · rw [shift,slope]; exact hnear.le
  · simpa only [shift] using hfail

private theorem centered_slope_radius {C K τ U : ℝ} {a : ℝ} {l H c k : ℂ}
    (hC : 1 ≤ C) (hK : 16*C ≤ K) (hτ : 0 < τ) (hU : 0 < U) (hu : U ≤ 1)
    (bin : EllipticRadialBin) (hb : bin.centeredBounds C τ U a l H c k) :
    8*‖l‖ < bin.slopeRadius K τ U := by
  have hCK : 8*C*τ < K*τ := mul_lt_mul_of_pos_right (by linarith only [hC,hK]) hτ
  have hCτ : 0 ≤ C*τ := mul_nonneg (zero_le_one.trans hC) hτ.le
  cases bin with
  | positive =>
    have hβ : EllipticRadialBin.factor τ U ≤ 1 := min_le_left ..
    have hl := hb.2.1.trans (mul_le_of_le_one_right (mul_nonneg hCτ (pow_nonneg hU.le _)) hβ)
    calc 8*‖l‖ ≤ 8*(C*τ*U^3) := by gcongr
         _ = (8*C*τ)*U^3 := by ring
         _ < _ := mul_lt_mul_of_pos_right hCK (pow_pos hU _)
  | small =>
    have hl := hb.2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hU.le hu (by decide : 2 ≤ 3)) hCτ)
    calc 8*‖l‖ ≤ 8*(C*τ*U^2) := by gcongr
         _ = (8*C*τ)*U^2 := by ring
         _ < _ := mul_lt_mul_of_pos_right hCK (pow_pos hU _)

private theorem analytic_at_translated_parent {f : (Fin 2 → ℂ) → ℂ} {x y : Fin 2 → ℝ}
    (V : TaylorParent 2) (hV : V.f=fun z ↦ f (realSlice x+z)) (hy : ‖y‖ ≤ (V.L:ℝ)) :
    AnalyticAt ℝ (realChartValue f) (x+y) := by
  have h : AnalyticAt ℝ (realChartValue V.f) y := analytic_realChartValue
    (V.family.analytic _ (mem_closedBall_zero_iff.mpr ((norm_realSlice_eq _).le.trans hy)))
  have he : realChartValue V.f ∘ (fun z ↦ z-x) = realChartValue f := by
    funext z
    have hz : realSlice x + realSlice (z-x) = realSlice z := by
      ext1 i; simp [realSlice]
    change (V.f (realSlice (z-x))).re=_
    rw [hV]; exact congrArg (fun v ↦ (f v).re) hz
  rw [←he]
  apply AnalyticAt.comp _ (analyticAt_id.sub analyticAt_const)
  change AnalyticAt ℝ (realChartValue V.f) (x+y-x)
  simpa using h

theorem elliptic_normal_prepared_scale {D b P : ℝ} (hD : 1 ≤ D) (hP : 0 < P) :
    ∃ C B : ℝ, 1 ≤ C ∧ C ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
      ∀ {g θ f x τ A} (H : EllipticNormalCenter g P θ (realChartValue f) x)
        (J : EllipticAngularParent f x (ellipticNormalCoordinates g (realChartValue f) x) D τ A),
      θ ≤ 1/8 → 0 < τ → τ ≤ ε → (¬∃ m ≤ 37, LocalSquareFactors f b 0 K m) →
      ∀ {ψ x₀ ℓ}, 0 < ℓ → realChartValue f=microProfile ψ x₀ ℓ →
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ C*ρ^2 ∧ ρ^5 ≤ C*τ ∧
        (bin = .small → ρ = Real.sqrt τ) ∧ ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ →
        bin.preparedCenter (.normal (D:=4*C+1)) K τ U P ℓ x₀ ψ ∧
        ∃ η ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors f b η K m := by
  obtain ⟨C,B,hC,hCB,choose⟩ := elliptic_angular_parent_physical_scale (b:=b) (R₀:=P) hD
  let B' := max B (16*C)
  refine ⟨C,B',hC,hCB.trans (le_max_left ..),?_⟩
  intro K hBK
  have hCK := (le_max_right B (16*C)).trans hBK
  have hK : 0 < K := by linarith only [hC,hCK]
  obtain ⟨ε,hε,pick⟩ := choose K ((le_max_left ..).trans hBK)
  obtain ⟨δ,hδ,len⟩ := elliptic_small_parent_scale (by linarith only [hD] : 0 ≤ 2*8^6*D)
    zero_lt_one zero_lt_one (by linarith only [hK] : 0 < K+1)
  refine ⟨min ε (min δ 1),lt_min hε (lt_min hδ zero_lt_one),?_⟩
  intro g θ f x τ A H J hθ hτ hτε hfail ψ x₀ ℓ hℓ he
  let w := ellipticNormalCoordinates g (realChartValue f) x
  obtain ⟨hγ,hγ',hs,hd,hdb⟩ := H.parameter_bounds hθ
  have hd₀ : w 2 ≠ 0 := by linarith only [hd]
  have hx : ‖x‖ ≤ P := H.center_norm.trans (by linarith)
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hbin,hwin⟩ := pick J hτ (hτε.trans (min_le_left ..)) hx hγ hγ' hs hd hdb hfail
  obtain ⟨V,hV,_,hr,_⟩ := J.raw_parent hD hτ hs hdb hd₀
  have hlen := (len hτ (hτε.trans ((min_le_right ..).trans (min_le_left ..))) (le_rfl : (0:ℝ) ≤ 0)
    (by simpa only [zero_pow (by decide : 5≠0),one_mul] using hτ.le) V.radius_pos hr).2
  have hreg {y : Fin 2 → ℝ} (hy : ‖y‖ ≤ K) := analytic_at_translated_parent V hV
    (hy.trans ((le_add_of_nonneg_right zero_le_one).trans (hlen.trans (half_le_self V.radius_pos.le))))
  have hreg₀ : AnalyticAt ℝ (realChartValue f) x := by
    simpa only [add_zero] using hreg (y:=0) (by simpa only [norm_zero] using hK.le)
  refine ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,?_,?_⟩
  · intro hb; subst bin; exact hbin
  intro U hρU hUρ
  have hU := hρ.trans_le hρU
  have hU₁ : U ≤ 1 := by linarith only [hUρ,hρ₁]
  obtain ⟨_,_,hb,hcert,hbad⟩ := hwin U hρU hUρ
  refine ⟨prepared_of_profile bin _ hℓ he hx hreg₀ ?_ ?_ hbad ?_,hcert⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (hreg ((mem_closedBall_zero_iff.mp hy).trans (mul_le_of_le_one_right hK.le hU₁))).continuousAt
  · exact (J.raw_slope_bound (by linarith only [hγ]) hγ' hs hdb hd₀).trans_lt
      (centered_slope_radius hC hCK hτ hU hU₁ bin hb)
  · exact H.nearby_bin hP hθ hreg₀ J.series hC (by linarith only [hC,hCK]) hτ
      (hτε.trans ((min_le_right ..).trans (min_le_right ..))) hU hU₁ bin hb

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
