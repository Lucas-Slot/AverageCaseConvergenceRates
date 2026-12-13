import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleReflection

/-! Pairing zeros across the unit circle and decreasing their total
analytic order on a compact reciprocal annulus. -/

noncomputable section

open Set Metric Complex Filter Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_circle_paired_root {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) {p : ℂ} (hp : p ∈ openAnnulus r r⁻¹)
    (hz : f p = 0) : f (conj p)⁻¹ = 0 := by
  have H := (elliptic_circle_symmetry hr hr₁ hf hn hp).trans hz
  change conj (f (conj (p⁻¹))) = 0 at H
  simpa only [map_inv₀, conj_conj, map_zero] using congrArg (starRingEnd ℂ) H

theorem elliptic_circle_outer_root {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ}
    (hpair : ∀ p ∈ closedAnnulus s s⁻¹, f p = 0 → f (conj p)⁻¹ = 0)
    {p : ℂ} (hp : p ∈ closedAnnulus s s⁻¹) (hz : f p = 0) :
    ∃ a ∈ closedAnnulus s s⁻¹, 1 ≤ ‖a‖ ∧ f a = 0 := by
  by_cases h : 1 ≤ ‖p‖
  · exact ⟨p,hp,h,hz⟩
  have hp₀ : 0 < ‖p‖ := hs.trans_le hp.1
  refine ⟨(conj p)⁻¹, ?_, ?_, hpair p hp hz⟩
  · change s ≤ ‖(conj p)⁻¹‖ ∧ ‖(conj p)⁻¹‖ ≤ s⁻¹
    rw [norm_inv, Complex.norm_conj]
    exact ⟨by simpa using (inv_le_inv₀ (inv_pos.mpr hs) hp₀).mpr hp.2,
      (inv_le_inv₀ hp₀ hs).mpr hp.1⟩
  · rw [norm_inv, Complex.norm_conj]
    exact (one_le_inv₀ hp₀).mpr (le_of_not_ge h)

private theorem finite_order {U : Set ℂ} (hU : IsPreconnected U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {w z : ℂ} (hw : w ∈ U)
    (hn : f w ≠ 0) (hz : z ∈ U) : analyticOrderAt f z ≠ ⊤ := by
  intro h
  exact hn ((hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz (analyticOrderAt_eq_top.mp h)) hw)

/-- Removing one reciprocal pair decreases the total order on any fixed finite
set of possible roots containing its chosen outer member. -/
theorem elliptic_circle_order_drop {U : Set ℂ} (hU : IsPreconnected U)
    (hzU : ∀ z ∈ U, z ≠ 0) {f g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g U)
    {a w : ℂ} (hw : w ∈ U) (hnw : f w ≠ 0)
    (he : ∀ z : ℂ, z ≠ 0 → ellipticCircleDivisor a z * g z = f z)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ U) (ha : a ∈ T) :
    (∑ z ∈ T, analyticOrderNatAt g z) < ∑ z ∈ T, analyticOrderNatAt f z := by
  let D := ellipticCircleDivisor a
  have hD : AnalyticOnNhd ℂ D U := fun z hz ↦
    (analyticAt_id.sub analyticAt_const).mul ((analyticAt_id.inv (hzU z hz)).sub analyticAt_const)
  have hew : D w*g w = f w := he w (hzU w hw)
  have hgw : g w ≠ 0 := fun h ↦ hnw (by rw [←hew,h,mul_zero])
  have hDw : D w ≠ 0 := fun h ↦ hnw (by rw [←hew,h,zero_mul])
  have hOrd (z : ℂ) (hz : z ∈ U) :
      analyticOrderNatAt f z = analyticOrderNatAt D z + analyticOrderNatAt g z := by
    have hh : D*g =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ne.mem_nhds (hzU z hz)] with y hy using he y hy
    change (analyticOrderAt f z).toNat = _
    rw [← analyticOrderAt_congr hh]
    exact analyticOrderNatAt_mul (hD z hz) (hg z hz)
      (finite_order hU hD hw hDw hz) (finite_order hU hg hw hgw hz)
  have haU := hT a ha
  have hDa : analyticOrderNatAt D a ≠ 0 := by
    have h := (hD a haU).analyticOrderAt_ne_zero.mpr (show D a = 0 by simp [D,ellipticCircleDivisor])
    intro H
    exact h (by rw [← Nat.cast_analyticOrderNatAt (finite_order hU hD hw hDw haU), H, Nat.cast_zero])
  apply Finset.sum_lt_sum
  · intro z hz
    rw [hOrd z (hT z hz)]; omega
  · exact ⟨a,ha,by rw [hOrd a haU]; omega⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
