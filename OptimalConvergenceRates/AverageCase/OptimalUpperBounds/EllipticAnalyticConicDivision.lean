import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticConicVanishing

/-! Division of a holomorphic bidisk function twice by uv-a. Near the
conic, the transverse coordinate uv-a identifies the quotient with a
jointly analytic second divided difference. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_analytic_conic_division {a : ℂ} (ha : a ≠ 0) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (ht : ∀ x ∈ U, x.1*x.2 = a → f x = 0)
    (hr : ∀ x ∈ U, x.1*x.2 = a → HasDerivAt (fun t : ℂ ↦ f ((1+t) • x)) 0 0) :
    ∃ Q : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ Q U ∧ ∀ x ∈ U, (x.1*x.2-a)^2*Q x = f x := by
  let B (x : ℂ × ℂ) := x.1*x.2-a
  let θ (x : ℂ × ℂ) := (x.1,B x)
  let ψ (p : ℂ × ℂ) := (p.1,(p.2+a)/p.1)
  let F := f ∘ ψ
  let D := axisSlope (axisSlope F)
  let Q (x : ℂ × ℂ) := if B x = 0 then D (θ x) else f x/(B x)^2
  have hB (x) : AnalyticAt ℂ B x := (analyticAt_fst.mul analyticAt_snd).sub analyticAt_const
  have hθ (x) : AnalyticAt ℂ θ x := analyticAt_fst.prod (hB x)
  have hψ (p : ℂ × ℂ) (hp : p.1 ≠ 0) : AnalyticAt ℂ ψ p :=
    analyticAt_fst.prod ((analyticAt_snd.add analyticAt_const).div analyticAt_fst hp)
  have hInv (x : ℂ × ℂ) (hx : x.1 ≠ 0) : ψ (θ x) = x := by
    refine Prod.ext rfl ?_
    dsimp [ψ,θ,B]; field_simp [hx] <;> ring
  have hbase (u : ℂ) (hu : u ≠ 0) : (ψ (u,0)).1*(ψ (u,0)).2=a := by
    dsimp [ψ]; field_simp [hu] <;> ring
  have hzero (u : ℂ) (hu : u ≠ 0) (hmem : ψ (u,0) ∈ U) : F (u,0) = 0 ∧ axisSlope F (u,0) = 0 := by
    have hc := hbase u hu
    have hv := elliptic_conic_vertical_zero ha hU hf ht hmem hc (hr _ hmem hc)
    refine ⟨ht _ hmem hc,?_⟩
    change dslope (fun t : ℂ ↦ f (u,(t+a)/u)) 0 0 = 0
    rw [dslope_same]
    have hcurve : HasDerivAt (fun t : ℂ ↦ (u,(t+a)/u)) (0,u⁻¹) 0 := by
      simpa only [one_div,id_eq] using (hasDerivAt_const (0:ℂ) u).prodMk (((hasDerivAt_id (0:ℂ)).add_const a).div_const u)
    have H := ((hf _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hcurve).deriv
    have he : ((0,u⁻¹) : ℂ × ℂ) = u⁻¹ • (0,1) := by ext <;> simp
    rw [he,map_smul,hv,smul_zero] at H
    exact H
  have hdiv (x : ℂ × ℂ) (hx : x.1 ≠ 0) (hmem : ψ (x.1,0) ∈ U) : B x^2*D (θ x) = f x := by
    obtain ⟨h₀,h₁⟩ := hzero _ hx hmem
    have H := axisSlope_mul F (θ x)
    have H' := axisSlope_mul (axisSlope F) (θ x)
    change B x*axisSlope F (θ x) = f (ψ (θ x))-F (x.1,0) at H
    change B x*D (θ x) = axisSlope F (θ x)-axisSlope F (x.1,0) at H'
    rw [hInv x hx,h₀,sub_zero] at H
    rw [h₁,sub_zero] at H'
    calc B x^2*D (θ x) = B x*(B x*D (θ x)) := by ring
         _ = f x := by rw [H',H]
  refine ⟨Q,?_,?_⟩
  · intro x hx
    by_cases hz : B x=0
    · have hxy : x.1*x.2=a := sub_eq_zero.mp hz
      have hx₀ : x.1 ≠ 0 := fun h ↦ ha (by rw [←hxy,h,zero_mul])
      have hθ₀ : θ x = (x.1,0) := Prod.ext rfl hz
      have hb₀ : ψ (x.1,0) = x := by rw [← hθ₀,hInv x hx₀]
      have hF : AnalyticAt ℂ F (x.1,0) := (hb₀.symm ▸ hf x hx).comp (f := ψ) (hψ _ hx₀)
      have hD₀ : AnalyticAt ℂ D (θ x) := hθ₀ ▸ analytic_axisSlope_zero (analytic_axisSlope_zero hF)
      have hpr : ContinuousAt (fun y : ℂ × ℂ ↦ ψ (y.1,0)) x :=
        (hψ (x.1,0) hx₀).continuousAt.comp (f := fun y : ℂ × ℂ ↦ (y.1,0)) (continuous_fst.prodMk continuous_const).continuousAt
      apply (hD₀.comp (f := θ) (hθ x)).congr
      symm
      filter_upwards [continuous_fst.continuousAt (isOpen_ne.mem_nhds hx₀),hpr (hU.mem_nhds (hb₀.symm ▸ hx))] with y hy hmem
      by_cases h : B y=0
      · exact if_pos h
      · exact (if_neg h).trans ((div_eq_iff (pow_ne_zero _ h)).mpr ((hdiv y hy hmem).symm.trans (mul_comm ..)))
    · apply ((hf x hx).div ((hB x).pow 2) (pow_ne_zero _ hz)).congr
      symm
      filter_upwards [(hB x).continuousAt (isOpen_ne.mem_nhds hz)] with y hy using if_neg hy
  · intro x hx
    by_cases hz : B x=0
    · have H := ht x hx (sub_eq_zero.mp hz)
      change B x^2*Q x=f x
      simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,H]
    · change B x^2*Q x=f x
      simp only [Q,if_neg hz]; field_simp [hz]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
