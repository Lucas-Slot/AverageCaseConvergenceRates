import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticStationaryTraceApproximation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticHarmonicTraceFactor

/-! The centered stationary conic and its balanced factor from the actual
perturbation of the radial square. The Fourier approximation, the two
bounding circles and the zero count all follow from the fifth-order error. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds



theorem elliptic_stationary_harmonic_factor {b D B : ℝ} (hb : 8 ≤ b) (hD : 1 ≤ D) (hB : 0 ≤ B) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ {R τ β c₀ : ℝ}, 0 < R → R ≤ 1 → 0 < τ → 0 < β → β ≤ B →
      D*τ/R^4 ≤ 1/16 → R ≤ κ*β → τ*β ≤ κ → ∀ {P : ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ P (ball 0 (4*b)) → (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) →
      ∀ h : Fin 4 → ℂ, ‖ellipticScaledModes R h‖ = τ*R^4*β →
      (∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ D*τ*R^5) →
      ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 (2*b)) ∧
        (∀ x ∈ ball (0 : ℂ × ℂ) (2*b), ‖G x‖ ≤ D*τ/R^4 ∧
          (x.2=conj x.1 → (G x).im=0) ∧ (x.1*x.2 = ((R^2 : ℝ) : ℂ) →
          HasDerivAt (fun t : ℂ ↦ ellipticPhysicalProfile (R^2) c₀ P ((1+t) • x)) 0 (G x))) ∧
        ∃ c ∈ Icc 0 (max 0 c₀), |c₀-c| ≤ 9*(τ*R^4*β) ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus (R/(2*b)) (R/(2*b))⁻¹) ∧
          (∀ z ∈ openAnnulus (R/(2*b)) (R/(2*b))⁻¹, H z*ellipticCircleReflect H z = ellipticConicTrace R c₀ P G z-c) ∧
          (∀ z : ℂ, ‖z‖ = R/b → ‖H z‖^2 ≤ K*τ*β) ∧
          (∀ z : ℂ, ‖z‖ = b/R → ‖H z‖^2 ≤ K*τ/β) := by
  have hb₀ : 0 < b := by linarith
  have hD₀ : 0 < D := by linarith
  obtain ⟨η,K,hη,hK,factor⟩ := elliptic_harmonic_trace_factor hb₀ (by positivity : 0 ≤ 2*D) hB
  obtain ⟨κ₀,hκ₀,approx⟩ := elliptic_stationary_trace_tolerance hη
  let κ := κ₀/D
  have hκ : 0 < κ := div_pos hκ₀ hD₀
  have hκle : κ ≤ κ₀ := div_le_self hκ₀.le hD
  refine ⟨κ,K,hκ,hK,?_⟩
  intro R τ β c₀ hR hR₁ hτ hβ hβB hsm hRβ hτβ P hP hbP hpos h hh herr
  let v := τ*R^4*β
  have hv : 0 < v := by dsimp [v]; positivity
  have hL : 0 < 2*b := by positivity
  have hRL : R < 2*b := by linarith
  have hL₄ : 2*(2*b)=4*b := by ring
  have hf := hL₄.symm ▸ hP
  have hbp : ∀ w ∈ ball (0 : ℂ × ℂ) (2*(2*b)), ‖P w‖ ≤ D*τ := by rwa [hL₄]
  obtain ⟨G,hG,S,hstationary⟩ := elliptic_real_stationary_graph hR hL hsm hf hbp (by rwa [hL₄])
  have hg (x : ℂ × ℂ) (hx : x ∈ ball 0 (2*b)) := (S x hx).1
  have hgr (x : ℂ × ℂ) (hx : x ∈ ball 0 (2*b)) := (S x hx).2.1
  refine ⟨G,hG,S,?_⟩
  obtain ⟨hF,hFn,hFb⟩ := elliptic_physical_trace_bounds hR hL hRL (mul_nonneg hD₀.le hτ.le) hsm hf hbp
    (by simpa only [hL₄] using hpos) hG hg hgr
  let r := R/(2*b)
  have hr : 0 < r := div_pos hR hL
  have hr₄ : r < 1/4 := (div_lt_iff₀ hL).mpr (by linarith only [hR₁,hb])
  have hrb : b/R < r⁻¹ := by rw [show r⁻¹ = (2*b)/R by simp [r]]; exact div_lt_div_of_pos_right (by linarith) hR
  let h' := v⁻¹ • ellipticScaledModes R h
  have hh' : ‖h'‖ = 1 := by
    change ‖v⁻¹ • ellipticScaledModes R h‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le),hh,←show v = τ*R^4*β from rfl,inv_mul_cancel₀ hv.ne']
  have hrepr (z : ℂ) : ellipticConicModes h (ellipticConicPoint R z) = (v : ℂ)*ellipticCentralHarmonics h' z := by
    have he := ellipticConicModes_central R h z 1
    simp only [one_smul,one_mul] at he
    have hback : v • h' = ellipticScaledModes R h := by simp [h',smul_smul,hv.ne']
    have H := ellipticConicModes_smul v h' (z,z⁻¹)
    rw [hback] at H
    exact he.trans H
  refine factor hr hr₄ hR hR₁ (by linarith only [hR₁,hb]) hrb hτ hβ hβB hF hFn ?_ h' hh' ?_
  · intro z hz
    have hbr : r < b/R := hr₄.trans (by rw [lt_div_iff₀ hR]; linarith only [hR₁,hb])
    have hza : z ∈ openAnnulus r r⁻¹ := ⟨hz ▸ hbr,hz ▸ hrb⟩
    exact (hFb z hza).trans_eq (by ring)
  · intro z hz
    have hza : z ∈ openAnnulus r r⁻¹ :=
      ⟨hr₄.trans_le hz.1, hz.2.trans_lt (by simpa using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1/4) hr).mpr hr₄)⟩
    have hx := ellipticConicPoint_mem hR hL hza
    have h₅ : D*τ*R^5 ≤ κ₀*v := by
      have H := mul_le_mul_of_nonneg_left hRβ hD₀.le
      have he : D*κ=κ₀ := by dsimp [κ]; field_simp [hD₀.ne']
      rw [←mul_assoc,he] at H
      dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_right H (mul_nonneg hτ.le (pow_nonneg hR.le 4))]
    have hsmall' : v ≤ κ₀*R^4 := by
      dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_right (hτβ.trans hκle) (pow_nonneg hR.le 4)]
    have herr' := approx hR hv (by positivity) h₅ hsmall' hh.le
      (hP.mono (closedBall_subset_ball (by linarith only [hR₁,hb] : 8*R < 4*b))) herr hz
      ((hg _ hx).trans (hsm.trans (by norm_num))) c₀ (hstationary _ hx)
    rw [hrepr] at herr'
    exact herr'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
