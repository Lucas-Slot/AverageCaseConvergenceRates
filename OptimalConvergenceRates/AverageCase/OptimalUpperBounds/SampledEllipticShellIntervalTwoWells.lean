import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordQuotient
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Two real wells of a nonnegative function with a positive fourth derivative -/

noncomputable section
open Set Filter Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Uniform two-line growth on a real interval. The two centers may coincide.
The strict endpoint test is satisfied by the dehomogenized projective chart. -/
theorem elliptic_interval_two_wells {l u m x₀ : ℝ} {f f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : ∀ z ∈ Icc l u, HasDerivAt f (f₁ z) z)
    (h₂ : ∀ z ∈ Icc l u, HasDerivAt f₁ (f₂ z) z)
    (h₃ : ∀ z ∈ Icc l u, HasDerivAt f₂ (f₃ z) z)
    (h₄ : ∀ z ∈ Icc l u, HasDerivAt f₃ (f₄ z) z)
    (hm : ∀ z ∈ Icc l u, m ≤ f₄ z) (hp : ∀ z ∈ Icc l u, 0 ≤ f z)
    (hx₀ : x₀ ∈ Icc l u) (hl : f x₀ < f l) (hu : f x₀ < f u) :
    ∃ a ∈ Ioo l u, ∃ b ∈ Icc l u, ∀ x ∈ Icc l u,
      m/48*(x-a)^2*(x-b)^2 ≤ f x := by
  have hc : ContinuousOn f (Icc l u) := fun z hz ↦ (h₁ z hz).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn f₂ (Icc l u) := fun z hz ↦ (h₃ z hz).continuousAt.continuousWithinAt
  obtain ⟨a,ha,H⟩ : ∃ a ∈ Icc l u, ∀ z ∈ Icc l u, f a ≤ f z :=
    isCompact_Icc.exists_isMinOn ⟨x₀,hx₀⟩ hc
  have ha₀ : a ∈ Ioo l u := ⟨lt_of_le_of_ne ha.1 (by rintro rfl; linarith only [H x₀ hx₀,hl]),
    lt_of_le_of_ne ha.2 (by rintro rfl; linarith only [H x₀ hx₀,hu])⟩
  have Hmin : IsMinOn f (Icc l u) a := H
  have hda := (Hmin.isLocalMin (Icc_mem_nhds ha₀.1 ha₀.2)).hasDerivAt_eq_zero (h₁ a ha)
  let Q := ellipticChordQuotient f₂ a
  have hQ : ContinuousOn Q (Icc l u) := elliptic_chord_quotient_continuous hc₂ ha
  have hTaylor {z} (hz : z ∈ Icc l u) : f z = f a+(z-a)^2*Q z := by
    simpa [Q,hda] using elliptic_chord_taylor_division h₁ h₂ hc₂ ha hz
  have hpos' {z} (hz : z ∈ Icc l u) (hz' : z ≠ a) : 0 ≤ Q z := by
    have H₀ := H z hz
    rw [hTaylor hz] at H₀
    exact nonneg_of_mul_nonneg_right (by linarith only [H₀] : 0 ≤ (z-a)^2*Q z)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hz'))
  have hpos {z} (hz : z ∈ Icc l u) : 0 ≤ Q z := by
    by_cases hn : z = a
    · subst z
      apply ge_of_tendsto ((hQ.continuousAt (Icc_mem_nhds ha₀.1 ha₀.2)).continuousWithinAt :
        Tendsto Q (𝓝[>] a) (𝓝 (Q a)))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ha₀.1 ha₀.2)]
        with z hz' hzi using hpos' hzi (ne_of_gt hz')
    · exact hpos' hz hn
  obtain ⟨b,hb,Hb⟩ : ∃ b ∈ Icc l u, ∀ z ∈ Icc l u, Q b ≤ Q z :=
    isCompact_Icc.exists_isMinOn ⟨a,ha⟩ hQ
  refine ⟨a,ha₀,b,hb,?_⟩
  intro x hx
  have hmid : (x+b)/2 ∈ Icc l u := ⟨by linarith only [hx.1,hb.1],by linarith only [hx.2,hb.2]⟩
  have Hmid : m/48*(x-b)^2+2*Q ((x+b)/2) ≤ Q x+Q b :=
    elliptic_chord_quotient_midpoint h₃ h₄ hm ha hx hb
  have Hq : m/48*(x-b)^2 ≤ Q x := by linarith only [Hmid,Hb _ hmid,hpos hb]
  rw [hTaylor hx]
  nlinarith only [mul_le_mul_of_nonneg_left Hq (sq_nonneg (x-a)),hp a ha]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
