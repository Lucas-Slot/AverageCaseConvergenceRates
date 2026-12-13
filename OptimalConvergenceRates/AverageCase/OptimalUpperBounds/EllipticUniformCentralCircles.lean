import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralPolynomial

/-! Compactness of the bounded, nondegenerate family of eight-degree
central polynomials gives a single positive tolerance for both circles. -/

noncomputable section

open Set Metric Complex Finset Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_uniform_central_circles {m M : ℝ} (hm : 0 < m) :
    ∃ δ > 0, ∀ a : Fin 9 → ℂ, m ≤ ‖a‖ → ‖a‖ ≤ M → ∃ s ∈ Ioo (1/2 : ℝ) (3/4),
      ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → δ ≤ ‖(ellipticCentralPolynomial a).eval z‖ := by
  classical
  let K := closedBall (0 : Fin 9 → ℂ) M ∩ {a | m ≤ ‖a‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc (q : K) : ∃ U ∈ 𝓝 q.val, ∃ d > 0, ∃ s ∈ Ioo (1/2 : ℝ) (3/4), ∀ p ∈ U, ∀ z : ℂ,
      ‖z‖ = s ∨ ‖z‖ = s⁻¹ → d ≤ ‖(ellipticCentralPolynomial p).eval z‖ := by
    obtain ⟨s,hs,d,hd,H⟩ := ellipticCentralPolynomial_avoiding_circles (norm_pos_iff.mp (hm.trans_le q.property.2))
    have hsi : s⁻¹ ≤ 2 := by simpa using (inv_le_inv₀ (lt_trans (by norm_num) hs.1) (by norm_num : (0 : ℝ) < 1/2)).mpr hs.1.le
    refine ⟨ball q.val (d/4608),ball_mem_nhds _ (by positivity),d/2,by positivity,s,hs,?_⟩
    intro p hp z hz
    have hp' : ‖p-q.val‖ < d/4608 := by simpa only [mem_ball,dist_eq_norm] using hp
    have hz' : ‖z‖ ≤ 2 := by rcases hz with h|h <;> rw [h] <;> linarith only [hs.2,hsi]
    have hb := ellipticCentralPolynomial_norm (a := p-q.val) (by norm_num : (1 : ℝ) ≤ 2) hz'
    rw [ellipticCentralPolynomial_eval_sub] at hb
    have H' := norm_sub_norm_le ((ellipticCentralPolynomial q.val).eval z) ((ellipticCentralPolynomial p).eval z)
    rw [norm_sub_rev] at H'
    linarith only [hp',hb,H',H z hz]
  choose U hU d hd s hs H using hc
  obtain ⟨F,hF⟩ := hK.elim_nhds_subcover' (fun q hq ↦ U ⟨q,hq⟩) (fun q hq ↦ hU ⟨q,hq⟩)
  let E := insert 1 (F.image d)
  have hE : E.Nonempty := Finset.insert_nonempty ..
  let δ := E.min' hE
  have hδ : 0 < δ := by
    obtain H|H := Finset.mem_insert.mp (E.min'_mem hE)
    · change 0 < E.min' hE
      rw [H]; norm_num
    · obtain ⟨q,_,hq⟩ := Finset.mem_image.mp H
      change 0 < E.min' hE
      rw [← hq]
      exact hd q
  refine ⟨δ,hδ,?_⟩
  intro p hmp hpM
  have hpK : p ∈ K := ⟨mem_closedBall_zero_iff.mpr hpM,hmp⟩
  obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp (hF hpK)
  have hδq : δ ≤ d q := E.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d hq))
  exact ⟨s q,hs q,fun z hz ↦ hδq.trans (H q p hp z hz)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
