import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticUniformAnnularFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticTraceConstant

/-! A bounded factor of the stationary trace when the entire perturbation has size
(V). Its squared amplitude on each physical circle costs one power of (R^{-1}). -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_coarse_stationary_factor {R b V c₀ : ℝ} (hb : 16 ≤ b) (hR : 0 < R)
    (hR₁ : R ≤ 1) (hV : 0 ≤ V) (hsm : V/R^4 ≤ 1/16) {P : ℂ × ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (ball 0 (8*b))) (hbP : ∀ w ∈ ball (0 : ℂ × ℂ) (8*b), ‖P w‖ ≤ V)
    (hpos : ∀ w ∈ ball (0 : ℂ × ℂ) (8*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 (2*b)) ∧
      (∀ x ∈ ball (0 : ℂ × ℂ) (2*b), ‖G x‖ ≤ V/R^4 ∧ (x.2=conj x.1 → (G x).im=0) ∧
        (x.1*x.2 = ((R^2 : ℝ) : ℂ) →
          HasDerivAt (fun t : ℂ ↦ ellipticPhysicalProfile (R^2) c₀ P ((1+t) • x)) 0 (G x))) ∧
      ∃ c ∈ Icc 0 (max 0 c₀), |c₀-c| ≤ 2*V ∧ ∃ H : ℂ → ℂ,
        AnalyticOnNhd ℂ H (openAnnulus (R/(2*b)) (R/(2*b))⁻¹) ∧
        (∀ z ∈ openAnnulus (R/(2*b)) (R/(2*b))⁻¹,
          H z*ellipticCircleReflect H z = ellipticConicTrace R c₀ P G z-c) ∧
        ∀ z : ℂ, ‖z‖=R/b ∨ ‖z‖=b/R → ‖H z‖^2 ≤ 12*b*V/R := by
  have hb₀ : 0 < b := by linarith
  have hb₄ : 0 < 4*b := by positivity
  have h8 : 2*(4*b)=8*b := by ring
  have hlarge := h8.symm ▸ hP
  have bound : ∀ w ∈ ball (0 : ℂ × ℂ) (2*(4*b)), ‖P w‖ ≤ V := by rwa [h8]
  have pos : ∀ w ∈ ball (0 : ℂ × ℂ) (2*(4*b)), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w := by rwa [h8]
  obtain ⟨G,hG,S,_⟩ := elliptic_real_stationary_graph hR hb₄ hsm hlarge bound pos
  have inc : ball (0 : ℂ × ℂ) (2*b) ⊆ ball 0 (4*b) := ball_subset_ball (by linarith)
  refine ⟨G,hG.mono inc,fun x hx ↦ S x (inc hx),?_⟩
  let F := ellipticConicTrace R c₀ P G
  let r := R/(4*b)
  let L := b/R
  let A := openAnnulus r r⁻¹
  have hF := elliptic_physical_trace_bounds hR hb₄ (by linarith only [hb,hR₁]) hV hsm hlarge bound pos
    hG (fun x hx ↦ (S x hx).1) (fun x hx ↦ (S x hx).2.1)
  have hr : 0 < r := div_pos hR hb₄
  have hr₄ : r < 1/4 := (div_lt_iff₀ hb₄).mpr (by linarith only [hb,hR₁])
  have hr₁ : r < 1 := by linarith
  have hu (z : ℂ) (hz : ‖z‖=1) : z ∈ A := ⟨hz ▸ hr₁,hz ▸ (one_lt_inv₀ hr).mpr hr₁⟩
  have hL : 1 ≤ L := (one_le_div hR).mpr (by linarith only [hb,hR₁])
  have hL₀ := zero_lt_one.trans_le hL
  have hLr : 3*L < r⁻¹ := by
    dsimp only [r,L]; rw [inv_div,←mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith) hR
  obtain ⟨c,hc,hc₀,hn⟩ := elliptic_trace_constant_of_oscillation (by positivity : 0 ≤ 2*V)
    (f:=F) hF.2.1 (fun z hz ↦ by
      have hh := (Complex.abs_re_le_norm (F z-(c₀:ℂ))).trans (hF.2.2 z (hu z hz))
      simpa only [Complex.sub_re,Complex.ofReal_re] using hh)
  have hres (z : ℂ) (hz : z ∈ A) : ‖F z-(c:ℂ)‖ ≤ 4*V := by
    rw [show F z-(c:ℂ)=(F z-(c₀:ℂ))+((c₀-c:ℝ):ℂ) by push_cast; ring]
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hF.2.2 z hz,hc₀]
  obtain ⟨H,hH,he⟩ := elliptic_uniform_annular_factor hr hr₄ hL hLr (by positivity : 0 ≤ 4*V)
    (fun z hz ↦ (hF.1 z hz).sub analyticAt_const) hn hres
  have h2L : 2*L=(R/(2*b))⁻¹ := by simp only [L,inv_div,mul_div_assoc]
  have hiL : (2*L)⁻¹=R/(2*b) := by rw [h2L,inv_inv]
  let C := closedAnnulus (2*L)⁻¹ (2*L)
  have intC : openAnnulus (R/(2*b)) (R/(2*b))⁻¹ ⊆ C := fun _ hz ↦
    ⟨hiL.trans_le hz.1.le,hz.2.le.trans_eq h2L.symm⟩
  refine ⟨c,hc,hc₀,H,hH.mono intC,fun z hz ↦ (he z (intC hz)).1,?_⟩
  intro z hz
  have hh : L⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ L := by
    have hi := (inv_le_one_of_one_le₀ hL).trans hL
    rcases hz with h|h
    · have h' : ‖z‖=L⁻¹ := by simpa only [L,inv_div] using h
      exact ⟨h'.ge,h'.trans_le hi⟩
    · exact ⟨h ▸ hi,h.le⟩
  have hL₂ : L ≤ 2*L := by linarith
  have hzc : z ∈ C := ⟨((inv_le_inv₀ (by positivity) hL₀).mpr hL₂).trans hh.1,hh.2.trans hL₂⟩
  exact (he z hzc).2.trans_eq (by dsimp only [L]; ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
