import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalTiltCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTerminalSurface
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryResidualTrace

/-! Local square factors for the stationary section give factors for the
original terminal residual, with explicit conversion of radius, height
and amplitude. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_residual_trace {h : ℕ} {R K X Y q t H : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hq : 0 < q) (ht : 0 < t) (hH : 0 < H) :
    ∃ τ B : ℝ, 0 < τ ∧ 0 < B ∧ ∀ {σ : ℝ}, 0 < σ → σ ≤ τ →
      ∀ {d : ℕ}, 1 ≤ d → ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      let slots := univ.map (softFlagEmbedding h)
      ∀ I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ),
        (∀ y ∈ ball 0 R, ∀ z ∈ closedBall 0 R, z + tiltError d slots p (complexFrame U) z = y → z = I y) →
        ∀ (v : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (w : (Fin 2 → ℂ) → (Fin (1+h) → ℂ)),
        (∀ z, ‖z‖ ≤ q → σ+‖z‖ ≤ 1 → AnalyticAt ℂ v z ∧ AnalyticAt ℂ w z ∧
          ‖v z‖ ≤ X*(σ+‖z‖) ∧ ‖w z‖ ≤ Y*(σ+‖z‖)^2) →
        (∀ z : Fin 2 → ℝ, ‖z‖ ≤ q → (∀ i, (v (realSlice z) i).im = 0) ∧ ∀ i, (w (realSlice z) i).im = 0) →
        ∀ (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ) (F : (Fin 2 → ℂ) → ℂ) {a m : ℝ},
        0 < a → 0 < m →
        (∀ z : Fin 2 → ℝ, ‖z‖ ≤ q → f (v (realSlice z),w (realSlice z)) = (m : ℂ)*F (realSlice (a • z))) →
        let e := packFlagProduct h
        let g (z) := f (e.symm (I (e z)))
        ∀ {J M : ℝ}, HasStationarySection g σ t H J M →
        ∃ (b : (Fin 2 → ℂ) → ℂ) (G : (Fin 2 → ℂ) → (Fin (1+h) → ℂ)),
          (∀ z, b z = g (z,G z)) ∧ (∀ z ∈ ball 0 t, ‖G z‖ ≤ J*(σ+‖z‖)^2 ∧
            AnalyticAt ℂ G z ∧ fiberGradient g (z,G z) = 0) ∧
          (∀ z : Fin 2 → ℝ, ‖z‖ < t → ∀ i, (G (realSlice z) i).im = 0) ∧
          AnalyticOnNhd ℂ b (ball 0 t) ∧ (∀ z ∈ ball 0 t, ‖b z‖ ≤ M) ∧
          (∀ z : Fin 2 → ℝ, ‖z‖ < t → 0 ≤ b (realSlice z) ∧ (b (realSlice z)).re ≤ (g (realSlice z,0)).re) ∧
          (∀ x : Fin 2 → ℝ, ‖x‖ < t → ∀ w : Fin (1+h) → ℝ, ‖w‖ < H/2 →
            (b (realSlice x)).re ≤ (g (realSlice x,realSlice w)).re) ∧
          ∀ {N : ℕ} {η C : ℝ}, LocalSquareFactors b (B*σ) η C N →
            LocalSquareFactors F (a*σ) (m⁻¹*η) (m⁻¹*max C (2*H^2)) (N+2*(1+h)^2) := by
  obtain ⟨τ₀,B,h₀,hB,Htilt⟩ := terminal_tilt_coordinates (h := h) hR hK hX hY hq
  let τ := min τ₀ (min (1/2) (min q (min (t/(2*B)) (H/(16*(Y+1))))))
  have hτ : 0 < τ := lt_min h₀ (lt_min (by norm_num) (lt_min hq (lt_min (by positivity) (by positivity))))
  refine ⟨τ,B,hτ,hB,?_⟩
  intro σ hσ hστ d hd p U hU slots I hI v w hvw hr f F a m ha hm he e g J M hSec
  have hσ₀ := hστ.trans (min_le_left .. : τ ≤ τ₀)
  have hσhalf := hστ.trans ((min_le_right ..).trans (min_le_left ..) : τ ≤ 1/2)
  have hσ₁ : σ ≤ 1 := by linarith
  have hσq := hστ.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) : τ ≤ q)
  have hsub := hστ.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) :
    τ ≤ min (t/(2*B)) (H/(16*(Y+1))))
  have hBt := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (hsub.trans (min_le_left ..))
  have hYH := (le_div_iff₀ (by positivity : 0 < 16*(Y+1))).mp (hsub.trans (min_le_right ..))
  obtain ⟨V,hV,hVr⟩ := Htilt hσ hσ₀ hd p U hU I hI v w hvw hr
  obtain ⟨G,hG,hGr,hba,hbb,hbr,hmin,htr⟩ := hSec.residual_trace
  refine ⟨fun z ↦ g (z,G z),G,fun _ ↦ rfl,fun z hz ↦ ⟨(hG z hz).1,(hG z hz).2.2⟩,hGr,hba,hbb,hbr,hmin,?_⟩
  intro N η C hb
  let f' (z : Fin 2 → ℂ) := (m : ℂ) * F ((a : ℂ) • z)
  have hs (z : Fin 2 → ℝ) : (a : ℂ) • realSlice z = realSlice (a • z) := by ext i; simp [realSlice,smul_eq_mul]
  have hreal (z : Fin 2 → ℝ) (hz : ‖z‖ ≤ σ) : ∃ w, V (realSlice z) = realSlice w :=
    ⟨fun i ↦ (V (realSlice z) i).re,funext fun i ↦ Complex.ext rfl (hVr z hz i)⟩
  have hh : LocalSquareFactors f' σ η (max C (2*H^2)) (N+2*(1+h)^2) := by
    apply htr (fun _ ↦ 0) f' (by simpa only [add_zero] using hb) V w
    · intro z hz
      have h := hV z hz
      refine ⟨h.1,(hvw z (hz.trans hσq) (by linarith only [hz,hσhalf])).2.1,h.2.1,?_,?_⟩
      · linarith only [h.2.1,hBt,ht]
      · nlinarith only [h.2.2.1,hYH,mul_le_mul_of_nonneg_left (sq_le hσ.le hσ₁) hY,hH,hσ.le]
    · intro z hz
      exact ⟨hreal z hz,(hr z (hz.trans hσq)).2⟩
    · intro z hz
      have H' := (hV (realSlice z) ((norm_realSlice_le z).trans hz)).2.2.2
      change f' (realSlice z) = f (e.symm (I (e _))) + 0
      rw [H',ContinuousLinearEquiv.symm_apply_apply,add_zero,he z (hz.trans hσq)]
      simp only [f',hs]
  exact hh.rescale_amplitude ha (inv_nonneg.mpr hm.le) fun z _ ↦ by
    dsimp only [f']; rw [hs,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hm.ne'),one_mul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
