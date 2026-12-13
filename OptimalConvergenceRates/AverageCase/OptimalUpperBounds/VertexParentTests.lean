import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCertificatePullback
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! The two vertex alternatives for an actual Taylor parent. A stop gives bounded
analytic factors on the original real disk. Failure gives coefficient inequalities
with explicit dependence on the cutoff, the parent, and the rectangular scale. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexTestFrame (P : TaylorParent 2) where
  p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ
  analytic : HasFPowerSeriesAt P.f p 0
  a : ℝ
  γ : ℝ
  T : ℝ
  amplitude_pos : 0 < a
  scale_pos : 0 < γ
  normalized : a*vertexJetCoeff p 2 2=1
  radius_le : 4 ≤ T
  parent_le : T/(P.L : ℝ) ≤ 1/8
  rectangle_le : 4/γ+(|vertexShearOffset a (vertexJetCoeff p)|+4*|vertexShearSlope a (vertexJetCoeff p)|) ≤ T

namespace VertexTestFrame

variable {P : TaylorParent 2} (v : VertexTestFrame P)

abbrev coeff := vertexJetCoeff v.p
abbrev neck := vertexNeck v.a v.coeff
abbrev shift := vertexShearOffset v.a v.coeff
abbrev slope := vertexShearSlope v.a v.coeff
abbrev quartic := shearedHorizontalSeries v.a v.γ v.coeff
abbrev sixth := vertexSixthRemainder v.p v.T
abbrev mixed := vertexMixedSeries v.coeff v.T
abbrev contact := vertexContactError v.a v.γ v.T v.coeff v.sixth v.mixed
abbrev transverse := vertexTransverseError v.a v.γ v.T v.coeff v.sixth v.mixed
abbrev unscale := (v.γ^2*v.a)⁻¹

def covers (r R : ℝ) : Prop := r ≤ R ∧ v.γ*(r*(1+|v.slope|)+|v.shift|) ≤ R

theorem unscale_pos : 0 < v.unscale := inv_pos.mpr (mul_pos (pow_pos v.scale_pos _) v.amplitude_pos)

theorem traces (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    let f := ((v.γ^2*v.a : ℝ) : ℂ)*P.f (realSlice ![x,y/v.γ-(v.shift+v.slope*x)])
    vertexRemainderProfile (v.γ*v.neck) 0 v.quartic v.contact x y = f ∧
    vertexRemainderProfile 0 (v.a*v.coeff 0 2) v.quartic v.transverse x y = f :=
  vertex_physical_shear P v.analytic v.normalized v.scale_pos v.radius_le v.parent_le v.rectangle_le x y hx hy

theorem positive (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    0 ≤ (((v.γ^2*v.a : ℝ) : ℂ)*P.f (realSlice ![x,y/v.γ-(v.shift+v.slope*x)])).re :=
  vertex_parent_nonnegative P v.amplitude_pos.le v.scale_pos v.radius_le v.parent_le v.rectangle_le x y hx hy

theorem contact_transfer {r h B : ℝ} {m : ℕ} (hr : v.covers r (1/128))
    (H : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ vertexRemainderProfile (v.γ*v.neck) 0 v.quartic v.contact
      (z 0) (z 1)) (1/128) h B m) : LocalSquareFactors P.f r (v.unscale*h) (v.unscale*B) m := by
  apply vertex_certificate_pullback v.amplitude_pos v.scale_pos hr.1 hr.2 _ H
  exact fun x y hx hy ↦ (v.traces x y (hx.trans (by norm_num)) (hy.trans (by norm_num))).1

theorem transverse_transfer {r h B : ℝ} {m : ℕ} (hr : v.covers r (1/16))
    (H : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ vertexRemainderProfile 0 (v.a*v.coeff 0 2) v.quartic v.transverse
      (z 0) (z 1)) (1/16) h B m) : LocalSquareFactors P.f r (v.unscale*h) (v.unscale*B) m := by
  apply vertex_certificate_pullback v.amplitude_pos v.scale_pos hr.1 hr.2 _ H
  exact fun x y hx hy ↦ (v.traces x y (hx.trans (by norm_num)) (hy.trans (by norm_num))).2

end VertexTestFrame

theorem vertex_parent_contact :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (P : TaylorParent 2) (v : VertexTestFrame P) (N : ℕ) {r : ℝ},
      v.covers r (1/128) → |v.γ*v.neck| ≤ c → ‖v.quartic‖ ≤ c →
      let q := ‖wienerVertical v.contact‖+‖v.contact‖^2
      chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*384) 4 ∨
        (v.γ*v.neck)^2 ≤ K*q ∧ v.γ^2*v.a*v.coeff 0 0 ≤ K*(N+2 : ℝ)^4*q := by
  obtain ⟨c,K,hc,hK,H⟩ := vertex_remainder_contact
  refine ⟨c,K,hc,hK,?_⟩
  intro P v N r hr hb hR q
  by_cases hf : chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*384) 4
  · exact Or.inl hf
  right
  have HH := H N _ _ _ hb hR (fun x y hx hy ↦ by
    have hx' := hx.trans (by norm_num : (1 : ℝ) ≤ 4)
    have hy' := hy.trans (by norm_num : (2 : ℝ) ≤ 4)
    rw [(v.traces x y hx' hy').1]
    exact v.positive x y hx' hy') (by
      rintro ⟨m,h,hm,hh,hθ,hs⟩
      exact hf ⟨v.unscale*h,m,mul_nonneg v.unscale_pos.le hh,
        mul_le_mul_of_nonneg_left hθ v.unscale_pos.le,hm,v.contact_transfer hr hs⟩)
  have he : v.quartic (0,0) = v.γ^2*(v.a*v.coeff 0 0) := shearedHorizontalSeries_coeff _ _ _ 0 (by decide)
  rw [he,← mul_assoc] at HH
  exact HH

theorem vertex_parent_transverse {P : TaylorParent 2} (v : VertexTestFrame P) (N : ℕ) {r : ℝ}
    (hr : v.covers r (1/16)) (hδ : v.a*v.coeff 0 2 ≤ 1/2) (hR : ‖v.quartic‖ ≤ 1/4096) :
    chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*(384*9^(N+4))) (8*(N+5)+1) ∨
      |v.a*v.coeff 0 2| ≤ 2^40*(N+2 : ℝ)^2*(|v.quartic (0,0)|+(v.quartic (1,0))^2+
        ‖wienerVertical v.transverse‖+‖v.transverse‖^2) := by
  by_cases hf : chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*(384*9^(N+4))) (8*(N+5)+1)
  · exact Or.inl hf
  right
  apply transverse_remainder_depth N hδ v.quartic v.transverse hR
  · intro x y hxy
    have hx : |x| ≤ 4 := by simpa using (le_max_left ..).trans (hxy.trans (by norm_num : (1 : ℝ)/2 ≤ 4))
    have hy : |y| ≤ 4 := by simpa using (le_max_right ..).trans (hxy.trans (by norm_num : (1 : ℝ)/2 ≤ 4))
    rw [(v.traces x y hx hy).2]
    exact v.positive x y hx hy
  · rintro ⟨m,hm,hs⟩
    exact hf ⟨_,m,mul_nonneg v.unscale_pos.le (by positivity),le_rfl,hm,v.transverse_transfer hr hs⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
