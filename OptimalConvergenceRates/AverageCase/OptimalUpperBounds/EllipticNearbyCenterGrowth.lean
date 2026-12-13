import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticShellCenterMean

/-! Failure of quadratic growth on a fixed compact sampling disk persists under
movement of the center. Only local joint continuity on that disk is needed. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem eventually_failed_quadratic_growth {X : Type*} [TopologicalSpace X]
    {F : X → TiltPlane → ℝ} {K : Set TiltPlane} {x : X} {κ : ℝ} (hK : IsCompact K)
    (hf : ∀ v ∈ K, ContinuousAt (fun p : X × TiltPlane ↦ F p.1 p.2) (x,v))
    (hbad : ¬ HasQuadraticGrowth (F x) K κ 0) :
    ∀ᶠ z in 𝓝 x, ¬ HasQuadraticGrowth (F z) K κ 0 := by
  have H (v : TiltPlane) (hv : v ∈ K) :
      ∃ y ∈ K, F x y-F x v < κ*‖y-v‖^2 := by
    by_contra! h
    exact hbad ⟨v,hv,fun y hy ↦ by simpa [tiltedObjective] using h y hy⟩
  let bad (z : X) (v : TiltPlane) := ∃ y ∈ K, F z y-F z v < κ*‖y-v‖^2
  have hnear (v : TiltPlane) (hv : v ∈ K) : ∀ᶠ p : X × TiltPlane in 𝓝 (x,v), bad p.1 p.2 := by
    obtain ⟨y,hy,hw⟩ := H v hv
    have hc : ContinuousAt (fun p : X × TiltPlane ↦ F p.1 y) (x,v) :=
      (hf y hy).comp (f := fun w : X × TiltPlane ↦ (w.1,y)) (x := (x,v))
        (continuousAt_fst.prodMk continuousAt_const)
    have hd : ContinuousAt (fun p : X × TiltPlane ↦ κ*‖y-p.2‖^2) (x,v) := by fun_prop
    exact ((hc.sub (hf v hv)).eventually_lt hd hw).mono fun p h ↦ ⟨y,hy,h⟩
  filter_upwards [hK.eventually_forall_of_forall_eventually hnear] with z hz
  rintro ⟨v,hv,hand⟩
  obtain ⟨y,hy,ht⟩ := hz v hv
  exact ht.not_ge (by simpa [tiltedObjective] using hand y hy)

theorem eventually_failed_micro_growth {f : (Fin 2 → ℝ) → ℝ} {x₀ x : Fin 2 → ℝ}
    {ℓ Y κ : ℝ} (hf : ∀ y ∈ tiltSamplingDisk Y, ContinuousAt f (x₀+ℓ • x+ℓ • WithLp.ofLp y))
    (hbad : ¬ HasQuadraticGrowth (fun y ↦ microProfile f (x₀+ℓ • x) ℓ (WithLp.ofLp y))
      (tiltSamplingDisk Y) κ 0) :
    ∀ᶠ z in 𝓝 x, ¬ HasQuadraticGrowth (fun y ↦ microProfile f (x₀+ℓ • z) ℓ (WithLp.ofLp y))
      (tiltSamplingDisk Y) κ 0 := by
  apply eventually_failed_quadratic_growth (tiltSamplingDisk_compact Y) _ hbad
  intro v hv
  have hm : Continuous (fun w : (Fin 2 → ℝ) × TiltPlane ↦ x₀+ℓ • w.1+ℓ • WithLp.ofLp w.2) :=
    (continuous_const.add (continuous_fst.const_smul ℓ)).add (((PiLp.continuous_ofLp ..).comp continuous_snd).const_smul ℓ)
  exact continuousAt_const.mul ((hf v hv).comp
    (f := fun w : (Fin 2 → ℝ) × TiltPlane ↦ x₀+ℓ • w.1+ℓ • WithLp.ofLp w.2)
    (x := (x,v)) hm.continuousAt)

/-- A strict slope bound and failed growth may both be checked at the true
center. Only the two trace widths require a mesh-dependent estimate. -/
theorem EllipticRadialBin.preparedCenter_of_true_center {D K τ ρ P₀ ℓ : ℝ}
    (bin : EllipticRadialBin) (frame : EllipticCubicFrame D) (x₀ x : Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℝ) (hx : ‖x‖ ≤ P₀)
    (hf : ∀ y ∈ tiltSamplingDisk (K*ρ), ContinuousAt f (x₀+ℓ • x+ℓ • WithLp.ofLp y))
    (hs : ContinuousAt (fun z ↦ ‖WithLp.toLp 2 (slopeCoefficients (microProfile f (x₀+ℓ • z) ℓ) 0)‖) x)
    (hslope : ‖WithLp.toLp 2 (slopeCoefficients (microProfile f (x₀+ℓ • x) ℓ) 0)‖ < bin.slopeRadius K τ ρ)
    (hbad : ¬HasQuadraticGrowth (fun v ↦ microProfile f (x₀+ℓ • x) ℓ (WithLp.ofLp v))
      (tiltSamplingDisk (K*ρ)) (K*τ*ρ^3) 0)
    (hrow : ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      (fun i ↦ binaryTaylorRow i (microProfile f (x₀+ℓ • z) ℓ) 0) ∈ bin.window frame K τ ρ Δ) :
    bin.preparedCenter frame K τ ρ P₀ ℓ x₀ f := by
  obtain ⟨ε,hε,hw⟩ := hrow
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((hs.eventually_lt_const hslope).and (eventually_failed_micro_growth hf hbad))
  refine ⟨x,hx,min ε (δ/2),lt_min hε (half_pos hδ),?_⟩
  intro Δ hΔ hbound z hz
  have hd' : dist z x < δ := by rw [dist_comm,dist_eq_norm]; linarith only [hz,hbound.trans (min_le_right ..),hδ]
  obtain ⟨h₁,h₂⟩ := hd hd'
  exact ⟨hw Δ hΔ (hbound.trans (min_le_left ..)) z hz,h₁.le,h₂⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
