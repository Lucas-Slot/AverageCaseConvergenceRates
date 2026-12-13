import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFinalDepthScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! The last polynomial division at positive depths. In one or two weak
directions, a failure of exact squares forces a depth of order the squared
analytic ratio with polynomial dependence on the lower Taylor rows. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_depth_certificate {P : TaylorParent 2} {T R : ℝ} (hT : 0 < T)
    (hcover : R ≤ T/4) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (H : ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(P.K+1))) m) :
    chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 := by
  obtain ⟨m,hm,hs⟩ := H
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have ht := (div_le_iff₀ hL).mp hTL
  have hpow := pow_le_pow_left₀ hT.le (by linarith only [ht,hL] : T ≤ (P.L : ℝ)) 4
  refine ⟨0,m,le_rfl,le_rfl,hm,hs.mono hcover ?_⟩
  apply (mul_le_mul_of_nonneg_right hpow (show 0 ≤ 1296*(P.K+1) by positivity [P.bound_nonneg])).trans_eq
  ring

theorem vertex_two_positive_depths {D R J M : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hJ : 0 < J) (hM : 1 ≤ M) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ (r t : DiskCompression) {A τ c α β : ℝ},
      0 < (r : ℝ) → 0 < (t : ℝ) → 1 ≤ A → 0 < τ → 1/(P.L : ℝ) ≤ D*τ → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      (r : ℝ)^2+(t : ℝ)^2 ≤ ε → J ≤ c → |c| ≤ M → |α| ≤ M → |β| ≤ M →
      realBinaryRow p 4=twoLineQuartic ((r : ℝ)^2) ((t : ℝ)^2) c α β →
      VertexDepthRows p r t A τ →
      chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 ∨
        min ((r : ℝ)^2) ((t : ℝ)^2) ≤ E*(A+1)^4*τ^2 := by
  obtain ⟨ε,b,hε,hb,Hcert⟩ := two_shallow_well_certificate hJ hM
  obtain ⟨E,hE,Hscale⟩ := vertex_final_depth_scale hD hb hR
  refine ⟨ε,E,hε,hE,?_⟩
  intro P p hp r t A τ c α β hr ht hA hτ hrad htail hsmall hc hc' hα hβ hq hrows
  rcases Hscale P p r t hr ht hA hτ hrad htail hrows with H|⟨T,hT,hR',hTL,hcoeff,h₆⟩
  · exact Or.inr H
  · exact Or.inl (vertex_depth_certificate hT hR' hTL
      (Hcert P p hp hT hTL r t hr ht hsmall hc hc' hα hβ hq hcoeff h₆))

theorem vertex_one_positive_depth {D R M η : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hM : 1 ≤ M) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ E : ℝ, 0 < E ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ (r : DiskCompression) {A τ a b c : ℝ},
      0 < (r : ℝ) → 1 ≤ A → 0 < τ → 1/(P.L : ℝ) ≤ D*τ → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      η ≤ a → 4*η^2 ≤ 4*a*c-b^2 → |a| ≤ M → |b| ≤ M → |c| ≤ M →
      2220*M^4*(r : ℝ)^2 ≤ η^5 → realBinaryRow p 4=shallowQuartic ((r : ℝ)^2) a b c →
      VertexDepthRows p r fullCompression A τ →
      chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 ∨ (r : ℝ)^2 ≤ E*(A+1)^4*τ^2 := by
  obtain ⟨b₀,hb₀,Hcert⟩ := single_shallow_well_certificate hM
  obtain ⟨E,hE,Hscale⟩ := vertex_final_depth_scale hD (mul_pos hb₀ (pow_pos hη 7)) hR
  refine ⟨E,hE,?_⟩
  intro P p hp r A τ a b c hr hA hτ hrad htail ha hdisc ha' hb hc hsmall hq hrows
  have hm : min ((r : ℝ)^2) ((fullCompression : ℝ)^2)=(r : ℝ)^2 := by
    simpa only [fullCompression,one_pow] using min_eq_left (pow_le_one₀ hr.le r.property.2 (n := 2))
  rcases Hscale P p r fullCompression hr zero_lt_one hA hτ hrad htail hrows with H|⟨T,hT,hR',hTL,hcoeff,h₆⟩
  · exact Or.inr (hm ▸ H)
  · exact Or.inl (vertex_depth_certificate hT hR' hTL (Hcert P p hp hT hTL r hr hη hη₁ ha hdisc ha' hb hc
      hsmall hq hcoeff (hm ▸ h₆)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
