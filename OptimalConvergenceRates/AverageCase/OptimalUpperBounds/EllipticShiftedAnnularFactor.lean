import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleExtension

/-! A shift by two Laurent indices balances the norms on the two physical
circles. The estimates are stated for squared moduli to avoid square roots. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_shifted_annular_factor {r s δ M : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : 1/4 ≤ s) (hs₁ : s < 1) (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (hbound : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → δ ≤ ‖f z‖)
    (hM : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedAnnulus s s⁻¹)
    (hroots : ∀ z ∈ closedAnnulus s s⁻¹, f z = 0 → z ∈ T)
    {N : ℕ} (hN : (∑ z ∈ T, analyticOrderNatAt f z) ≤ N) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus r r⁻¹) ∧
      (∀ z ∈ openAnnulus r r⁻¹, H z*ellipticCircleReflect H z = f z) ∧
      ∀ L : ℝ, 2 ≤ L → L < r⁻¹ →
        (∀ z : ℂ, ‖z‖ = L⁻¹ → ‖H z‖^2 ≤ L^4*M) ∧
        ∀ z : ℂ, ‖z‖ = L → ‖H z‖^2 ≤ ‖f z‖^2/(L^4*(δ/256^N)) := by
  obtain ⟨G,hG,hne,hbG,hlo⟩ := elliptic_circle_bounded_factor hr hrs hs hs₁ hδ hf hn hbound T hT hroots hN
  obtain ⟨hE,hprod⟩ := elliptic_circle_extension hr (hrs.trans hs₁) hf hG hne hn hbG
  let E := ellipticCircleExtend f G
  let H (z : ℂ) := (z⁻¹)^2*E z
  refine ⟨H,fun z hz ↦ (((analyticAt_id.inv (norm_pos_iff.mp (hr.trans hz.1))).pow 2).mul (hE z hz)),?_,?_⟩
  · intro z hz
    have hz₀ := norm_pos_iff.mp (hr.trans hz.1)
    have hsharp : ellipticCircleReflect H z = z^2*ellipticCircleReflect E z := by
      simp only [ellipticCircleReflect, diskReflect, H, map_mul, map_pow, map_inv₀, conj_conj, inv_inv]
    calc H z*ellipticCircleReflect H z = E z*ellipticCircleReflect E z := by
           rw [hsharp]; dsimp only [H]; field_simp [hz₀]
         _ = f z := hprod z hz
  · intro L hL _
    have hL₀ : 0 < L := by linarith
    have hL₂ : L⁻¹ ≤ 1/2 := by simpa [one_div] using (inv_le_inv₀ hL₀ (by norm_num : (0 : ℝ) < 2)).mpr hL
    have hδN : 0 < δ/256^N := by positivity
    constructor
    · intro z hz
      have hz₁ : ‖z‖ ≤ 1 := hz.le.trans (hL₂.trans (by norm_num))
      have he : E z = G z := if_pos hz₁
      have hb := elliptic_circle_factor_upper hG hbG hM z (mem_closedBall_zero_iff.mpr hz₁)
      calc ‖H z‖^2 = L^4*‖G z‖^2 := by simp only [H,norm_mul,norm_pow,norm_inv,hz,inv_inv,he]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    · intro z hz
      have hz₁ : 1 < ‖z‖ := by linarith
      have he : E z = f z/ellipticCircleReflect G z := if_neg hz₁.not_ge
      have hh : ‖conj (z⁻¹)‖ ≤ 1/2 := by simpa [norm_inv,hz] using hL₂
      have hden : δ/256^N ≤ ‖ellipticCircleReflect G z‖^2 := by
        simpa only [ellipticCircleReflect,diskReflect,Complex.norm_conj] using hlo (conj (z⁻¹)) hh
      calc ‖H z‖^2 = ‖f z‖^2/(L^4 * ‖ellipticCircleReflect G z‖^2) := by
             simp only [H,norm_mul,norm_div,norm_pow,norm_inv,hz,he,mul_pow,div_pow]
             ring
           _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by positivity) hδN)
             (mul_le_mul_of_nonneg_left hden (by positivity))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
