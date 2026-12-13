import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCirclePositiveFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleRootOrders

/-! A disk factor for a nonnegative analytic trace, including zeros on the
unit circle. A lower modulus on two surrounding circles and a bound on the
total multiplicity of the intervening zeros give a uniform interior estimate. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem divisor_bound {s : ℝ} (hs : 1/4 ≤ s) {a z : ℂ}
    (ha : a ∈ closedAnnulus s s⁻¹) (hz : z ∈ closedAnnulus s s⁻¹) :
    ‖ellipticCircleDivisor a z‖ ≤ 64 := by
  have hs₀ : 0 < s := by linarith
  have h₄ : s⁻¹ ≤ 4 := by simpa using (inv_le_inv₀ hs₀ (by norm_num : (0 : ℝ) < 1/4)).mpr hs
  have hzi := ((inv_le_inv₀ (hs₀.trans_le hz.1) hs₀).mpr hz.1).trans h₄
  have ha₄ := ha.2.trans h₄
  have hz₄ := hz.2.trans h₄
  have h₁ : ‖z-a‖ ≤ 8 := (norm_sub_le _ _).trans (by linarith)
  have h₂ : ‖z⁻¹-conj a‖ ≤ 8 := (norm_sub_le _ _).trans (by rw [norm_inv,Complex.norm_conj]; linarith)
  rw [ellipticCircleDivisor,norm_mul]
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem factor_induction {r s : ℝ} (hr : 0 < r) (hrs : r < s) (hs : 1/4 ≤ s)
    (hs₁ : s < 1) (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedAnnulus s s⁻¹) (n : ℕ) :
    ∀ (f : ℂ → ℂ), (∑ z ∈ T, analyticOrderNatAt f z) = n →
      AnalyticOnNhd ℂ f (openAnnulus r r⁻¹) → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) →
      (∀ z ∈ closedAnnulus s s⁻¹, f z = 0 → z ∈ T) → ∀ {δ : ℝ}, 0 < δ →
      (∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → δ ≤ ‖f z‖) →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧ (∀ z ∈ ball 0 1, G z ≠ 0) ∧
        (∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1/2 → δ/256^n ≤ ‖G z‖^2 := by
  let A := openAnnulus r r⁻¹
  let C := closedAnnulus s s⁻¹
  have hs₀ := hr.trans hrs
  have hS := (one_lt_inv₀ hs₀).mpr hs₁
  have hCA : C ⊆ A := fun _ hz ↦ ⟨hrs.trans_le hz.1,hz.2.trans_lt ((inv_lt_inv₀ hs₀ hr).mpr hrs)⟩
  have hcircle (z : ℂ) (hz : ‖z‖ = 1) : z ∈ C := by change s ≤ ‖z‖ ∧ ‖z‖ ≤ s⁻¹; rw [hz]; exact ⟨hs₁.le,hS.le⟩
  have hbd (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = s⁻¹) : z ∈ C := by
    change s ≤ ‖z‖ ∧ ‖z‖ ≤ s⁻¹
    rcases hz with h|h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
  have hzA (z : ℂ) (hz : z ∈ A) := norm_pos_iff.mp (hr.trans hz.1)
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_of_nonneg hs₀.le]
  have hwA := hCA (hbd (s : ℂ) (Or.inl hsn))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hsum hf hn hroots δ hδ hbound
    by_cases hfree : ∀ z ∈ C, f z ≠ 0
    · have hmin := elliptic_annulus_minimum hδ (hf.mono hCA) hfree hbound
      obtain ⟨G,hG,hne,hbG,hlo⟩ := elliptic_circle_positive_factor hδ
        (hf.mono (fun z hz ↦ hCA (hcircle z (by simpa [mem_sphere] using hz)))) hn
        (fun z hz ↦ hmin z (hcircle z hz))
      refine ⟨G,hG,fun z _ ↦ hne z,hbG,fun z hz ↦ ?_⟩
      exact (div_le_self hδ.le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 256^n)).trans
        (hlo z (mem_closedBall_zero_iff.mpr (by linarith)))
    push_neg at hfree
    obtain ⟨p,hp,hfp⟩ := hfree
    have pair (a : ℂ) (ha : a ∈ C) := elliptic_circle_paired_root hr (hrs.trans hs₁) hf hn (hCA ha)
    obtain ⟨a,ha,ha₁,hfa⟩ := elliptic_circle_outer_root hs₀ pair hp hfp
    have ha₀ := hzA a (hCA ha)
    obtain ⟨g,hg,hgn,he⟩ := elliptic_remove_circle_pair
      (fun z hz ↦ hCA (hcircle z (by simpa [mem_sphere] using hz))) hf hn ha₀ hfa (pair a ha hfa)
    have hwf := norm_pos_iff.mp (hδ.trans_le (hbound (s : ℂ) (Or.inl hsn)))
    let n' := ∑ z ∈ T, analyticOrderNatAt g z
    have hn' : n' < n := hsum ▸ elliptic_circle_order_drop
      (isConnected_openAnnulus hr.le ((hrs.trans hs₁).trans (one_lt_inv₀ hr |>.mpr (hrs.trans hs₁)))).isPreconnected
      hzA hg hwA hwf he T (fun z hz ↦ hCA (hT z hz)) (hroots a ha hfa)
    have hg₀ (z : ℂ) (hz : z ∈ C) (hgz : g z = 0) := hroots z hz (by rw [←he z (hzA z (hCA hz)),hgz,mul_zero])
    have hgb (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = s⁻¹) : δ/64 ≤ ‖g z‖ := by
      have hzc := hbd z hz
      have H := hbound z hz
      rw [←he z (hzA z (hCA hzc)),norm_mul] at H
      linarith only [H,mul_le_mul_of_nonneg_right (divisor_bound hs ha hzc) (norm_nonneg (g z))]
    obtain ⟨G,hG,hne,hbG,hlo⟩ := ih n' hn' g rfl hg hgn hg₀ (show 0 < δ/64 by positivity) hgb
    refine ⟨fun z ↦ (z-a)*G z,fun z hz ↦ (analyticAt_id.sub analyticAt_const).mul (hG z hz),?_,?_,?_⟩
    · intro z hz
      have hza : z ≠ a := fun h ↦ (mem_ball_zero_iff.mp hz).not_ge (h ▸ ha₁)
      exact mul_ne_zero (sub_ne_zero.mpr hza) (hne z hz)
    · intro z hz
      rw [norm_mul,mul_pow,hbG z hz,←he z (hzA z (hCA (hcircle z hz))),norm_mul,ellipticCircleDivisor_real a hz,
        Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    · intro z hz
      have hd : 1/2 ≤ ‖z-a‖ := by
        have hh := norm_sub_norm_le a z
        rw [norm_sub_rev a z] at hh
        linarith
      have hd₂ : 1/4 ≤ ‖z-a‖^2 := by nlinarith only [sq_nonneg (‖z-a‖-1/2),hd]
      calc δ/256^n ≤ δ/256^(n'+1) := div_le_div_of_nonneg_left hδ.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
           _ = (1/4)*(δ/64/256^n') := by rw [pow_succ]; ring
           _ ≤ ‖z-a‖^2*‖G z‖^2 := mul_le_mul hd₂ (hlo z hz) (by positivity) (sq_nonneg _)
           _ = _ := by rw [norm_mul,mul_pow]

/-- At most N zeros counted with multiplicity between two circles of lower
modulus δ give a disk factor with squared modulus at least δ/256^N on
the half-disk. The factor extends analytically across every boundary zero. -/
theorem elliptic_circle_bounded_factor {r s δ : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : 1/4 ≤ s) (hs₁ : s < 1) (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (hbound : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → δ ≤ ‖f z‖)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedAnnulus s s⁻¹)
    (hroots : ∀ z ∈ closedAnnulus s s⁻¹, f z = 0 → z ∈ T)
    {N : ℕ} (hN : (∑ z ∈ T, analyticOrderNatAt f z) ≤ N) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧ (∀ z ∈ ball 0 1, G z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → δ/256^N ≤ ‖G z‖^2 := by
  obtain ⟨G,hG,hne,hbG,hlo⟩ := factor_induction hr hrs hs hs₁ T hT _ f rfl hf hn hroots hδ hbound
  refine ⟨G,hG,hne,hbG,fun z hz ↦ ?_⟩
  exact (div_le_div_of_nonneg_left hδ.le (by positivity) (pow_le_pow_right₀ (by norm_num) hN)).trans (hlo z hz)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
