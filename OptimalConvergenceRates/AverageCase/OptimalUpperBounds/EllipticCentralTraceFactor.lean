import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularZeroCount
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralTraceEstimates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalAnnularFactor

/-! The finite central Fourier approximation supplies the bounding circles
and the uniform zero count for the shifted physical spectral factor. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_central_trace_zero_count {s δ D v : ℝ} (hs : s ∈ Ioo (1/2 : ℝ) (3/4))
    (hδ : 0 < δ) (hD : 0 ≤ D) (hv : 0 < v) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedAnnulus s s⁻¹))
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = s⁻¹ → δ*v ≤ ‖f z‖ ∧ ‖deriv f z‖ ≤ D*v) :
    ∃ T : Finset ℂ, (∀ z ∈ T, z ∈ closedAnnulus s s⁻¹) ∧
      (∀ z ∈ closedAnnulus s s⁻¹, f z = 0 → z ∈ T) ∧
      (∑ z ∈ T, analyticOrderNatAt f z : ℕ) ≤ 3*D/δ := by
  classical
  have hs₀ : 0 < s := lt_trans (by norm_num) hs.1
  have hs₁ : s < 1 := hs.2.trans (by norm_num)
  have hS := (one_lt_inv₀ hs₀).mpr hs₁
  have hS₂ : s⁻¹ ≤ 2 := by simpa using (inv_le_inv₀ hs₀ (by norm_num : (0 : ℝ) < 1/2)).mpr hs.1.le
  have hsn : ‖(s : ℂ)‖ = s := by simp [Real.norm_of_nonneg hs₀.le]
  have hw : (s : ℂ) ∈ closedAnnulus s s⁻¹ := ⟨hsn.ge, hsn.le.trans (hs₁.trans hS).le⟩
  have hfin := finite_zeros_closedAnnulus hs₀.le (hs₁.trans hS).le hf hw
    (norm_pos_iff.mp ((mul_pos hδ hv).trans_le (hb (s : ℂ) (Or.inl hsn)).1))
  let T := hfin.toFinset
  have hT (z : ℂ) : z ∈ T ↔ z ∈ closedAnnulus s s⁻¹ ∧ f z = 0 := hfin.mem_toFinset
  have hTc (z : ℂ) (hz : z ∈ T) := ((hT z).mp hz).1
  have hcover (z : ℂ) (hz : z ∈ closedAnnulus s s⁻¹) (h : f z = 0) := (hT z).mpr ⟨hz,h⟩
  refine ⟨T,hTc,hcover,?_⟩
  calc (∑ z ∈ T, analyticOrderNatAt f z : ℕ) ≤ (s+s⁻¹)*(D*v/(δ*v)) :=
         annular_zero_count_le hs₀ (hs₁.trans hS) (mul_pos hδ hv) hf hb T hTc hcover
       _ ≤ 3*(D*v/(δ*v)) := mul_le_mul_of_nonneg_right (by linarith only [hs₁,hS₂]) (by positivity)
       _ = 3*D/δ := by field_simp [hδ.ne', hv.ne']

theorem elliptic_annular_factor_of_central_approximation {m A b M : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ {r R τ β : ℝ}, 0 < r → r < 1/4 → 0 < R →
      2*R ≤ b → b/R < r⁻¹ → 0 < τ → 0 < β → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (openAnnulus r r⁻¹) → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) →
      (∀ z : ℂ, ‖z‖ = b/R → ‖f z‖ ≤ M*τ) →
      ∀ a : Fin 9 → ℂ, m ≤ ‖a‖ → ‖a‖ ≤ A →
      (∀ z ∈ closedAnnulus (1/4) 4, ‖z^4*f z - ((τ*R^4*β : ℝ) : ℂ)*(ellipticCentralPolynomial a).eval z‖ ≤ τ*R^4*β*ε) →
      ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus r r⁻¹) ∧
        (∀ z ∈ openAnnulus r r⁻¹, H z*ellipticCircleReflect H z = f z) ∧
        (∀ z : ℂ, ‖z‖ = R/b → ‖H z‖^2 ≤ K*τ*β) ∧
        (∀ z : ℂ, ‖z‖ = b/R → ‖H z‖^2 ≤ K*τ/β) := by
  obtain ⟨ε,d,C,hε,hd,hC,H⟩ := elliptic_central_trace_estimates hm hA
  obtain ⟨N,hN⟩ := exists_nat_ge (3*(8*C)/d)
  obtain ⟨K,hK,applyFactor⟩ := elliptic_physical_annular_factor hb hd (hC.le.trans (le_max_left C M)) N
  refine ⟨ε,K,hε,hK,?_⟩
  intro r R τ β hr hr₄ hR hRb hrb hτ hβ f hf hn hout a hma ha happ
  let v := τ*R^4*β
  have hv : 0 < v := by dsimp [v]; positivity
  have h₄ : 4 < r⁻¹ := by simpa using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1/4) hr).mpr hr₄
  have hsub : closedAnnulus (1/4) 4 ⊆ openAnnulus r r⁻¹ := fun _ hz ↦ ⟨hr₄.trans_le hz.1,hz.2.trans_lt h₄⟩
  have hfc := hf.mono hsub
  obtain ⟨hcen,s,hs,hbnd⟩ := H hv a hma ha f hfc happ
  have hs₀ : 0 < s := lt_trans (by norm_num) hs.1
  have hs₁ : s < 1 := hs.2.trans (by norm_num)
  have hsi : s⁻¹ ≤ 2 := by simpa using (inv_le_inv₀ hs₀ (by norm_num : (0 : ℝ) < 1/2)).mpr hs.1.le
  have hinc : closedAnnulus s s⁻¹ ⊆ closedAnnulus (1/4) 4 := fun z hz ↦
    ⟨(by linarith only [hs.1] : 1/4 ≤ s).trans hz.1, hz.2.trans (by linarith only [hsi])⟩
  obtain ⟨T,hT,hroots,hcard⟩ := elliptic_central_trace_zero_count hs hd (by positivity) hv (hfc.mono hinc) hbnd
  have hN' : (∑ z ∈ T, analyticOrderNatAt f z) ≤ N := by exact_mod_cast hcard.trans hN
  refine applyFactor hr (by linarith only [hr₄,hs.1]) (by linarith only [hs.1]) hs₁ hR hRb hrb hτ hβ hf hn
    ?_ ?_ ?_ T hT hroots hN'
  · intro z hz
    simpa only [v,mul_assoc] using (hbnd z hz).1
  · intro z hz
    have hc : z ∈ closedAnnulus (1/4) 4 := ⟨by linarith, by linarith⟩
    have H := (hcen z hc).trans (mul_le_mul_of_nonneg_right (le_max_left C M) hv.le)
    simpa only [v,mul_assoc] using H
  · exact fun z hz ↦ (hout z hz).trans (mul_le_mul_of_nonneg_right (le_max_right C M) hτ.le)


end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
