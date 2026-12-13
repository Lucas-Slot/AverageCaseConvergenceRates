import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMeasuredCoefficientBounds

/-! Strict Gaussian coefficient windows on every sufficiently fine grid
around the measured center at either of the two elliptic radial scales. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem EllipticNormalCenter.parameter_bounds {g P θ f x} (H : EllipticNormalCenter g P θ f x)
    (hθ : θ ≤ 1/8) :
    let w := ellipticNormalCoordinates g f x
    1/8 ≤ w 0 ∧ w 0 ≤ 1 ∧ |w 1| ≤ 1 ∧ 1/2 < w 2 ∧ |w 2| ≤ 2 := by
  intro w
  have hn := H.center_norm
  have hx : x ∈ closedBall (0 : Fin 2 → ℝ) P := mem_closedBall_zero_iff.mpr (by linarith only [hn,norm_nonneg x])
  have HF := H.frame x hx
  let q := g (ellipticRawQuartic (ellipticMeasuredRows f x))
  have hi (i : Fin 5) : |q i-ellipticRoundParameters i| ≤ θ :=
    (norm_le_pi_norm (q-ellipticRoundParameters) i).trans HF.1.le
  have h₀ : |w 0-1/4| ≤ θ := hi 0
  have h₁ : |w 1-0| ≤ θ := hi 1
  have h₂ : |w 2-1| ≤ θ := hi 2
  rw [sub_zero] at h₁
  refine ⟨?_,?_,h₁.trans (hθ.trans (by norm_num)),HF.2.1,?_⟩
  · linarith only [(abs_le.mp h₀).1,hθ]
  · linarith only [(abs_le.mp h₀).2,hθ]
  · rw [abs_le]; constructor <;> linarith only [(abs_le.mp h₂).1,(abs_le.mp h₂).2,hθ]

private theorem raw_window_at_center {g P θ f x} (H : EllipticNormalCenter g P θ f x)
    (hP : 0 < P) (hθ : θ ≤ 1/8) (hf : AnalyticAt ℝ f x)
    {C K w₄ w₃ w₂ a : ℝ} (hC : 1 ≤ C) (hK : 4*C ≤ K)
    (p₄ : 0 < w₄) (p₃ : 0 < w₃) (p₂ : 0 < w₂) (pa : 0 < a)
    (u₄ : w₄ ≤ 1) (u₃ : w₃ ≤ 1) (u₂ : w₂ ≤ 1) (ua : a ≤ 1)
    (hb : let w := ellipticNormalCoordinates g f x
      max |w 3| |w 4| ≤ 2*C*w₄ ∧ max |w 5| |w 6| ≤ 2*C*w₃ ∧
      max |w 9| |w 10| ≤ 2*C*w₂ ∧ |w 11| ≤ 2*C*a) :
    ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      ellipticMeasuredRows f z ∈ ellipticRadialWindow (EllipticCubicFrame.normal (D:=4*C+1))
        (K*w₄) (K*w₃) (K*Δ) (K*w₂) (K*a) := by
  let w := ellipticNormalCoordinates g f x
  obtain ⟨hγ,hγ',hs,hd,hdb⟩ := H.parameter_bounds hθ
  obtain ⟨h₇,h₈⟩ := H.trace_zero
  obtain ⟨h₄,h₃,h₂,ha⟩ := hb
  have hγpos : 0 < w 0 := by linarith only [hγ]
  have hCb : 0 ≤ 2*C := by linarith
  have hlim {u : ℝ} (hu : u ≤ 1) : 2*C*u ≤ 2*C := mul_le_of_le_one_right hCb hu
  have hn : ‖w‖ ≤ 2*C := by
    apply (pi_norm_le_iff_of_nonneg hCb).mpr
    intro i
    fin_cases i
    · change |w 0| ≤ _; rw [abs_of_pos hγpos]; linarith only [hγ',hC]
    · exact hs.trans (by linarith)
    · exact hdb.trans (by linarith)
    · exact (le_max_left ..).trans (h₄.trans (hlim u₄))
    · exact (le_max_right ..).trans (h₄.trans (hlim u₄))
    · exact (le_max_left ..).trans (h₃.trans (hlim u₃))
    · exact (le_max_right ..).trans (h₃.trans (hlim u₃))
    · change ‖w 7‖ ≤ 2*C; rw [show w 7 = 0 from h₇,norm_zero]; exact hCb
    · change ‖w 8‖ ≤ 2*C; rw [show w 8 = 0 from h₈,norm_zero]; exact hCb
    · exact (le_max_left ..).trans (h₂.trans (hlim u₂))
    · exact (le_max_right ..).trans (h₂.trans (hlim u₂))
    · exact ha.trans (hlim ua)
  have hball : ‖w‖ < 4*C+1 := hn.trans_lt (by linarith)
  have small {u : ℝ} (hu : 0 < u) : 2*C*u < K*u := mul_lt_mul_of_pos_right (by linarith) hu
  apply H.nearby_window hP hf (by linarith) hball
  intro i h7 h8; fin_cases i
  · exact (norm_le_pi_norm w 0).trans_lt hball
  · exact (norm_le_pi_norm w 1).trans_lt hball
  · exact (norm_le_pi_norm w 2).trans_lt hball
  · exact (le_max_left ..).trans_lt (h₄.trans_lt (small p₄))
  · exact (le_max_right ..).trans_lt (h₄.trans_lt (small p₄))
  · exact (le_max_left ..).trans_lt (h₃.trans_lt (small p₃))
  · exact (le_max_right ..).trans_lt (h₃.trans_lt (small p₃))
  · exact (h7 rfl).elim
  · exact (h8 rfl).elim
  · exact (le_max_left ..).trans_lt (h₂.trans_lt (small p₂))
  · exact (le_max_right ..).trans_lt (h₂.trans_lt (small p₂))
  · exact ha.trans_lt (small pa)

theorem EllipticNormalCenter.nearby_bin {g P θ f x} (H : EllipticNormalCenter g P θ f x)
    (hP : 0 < P) (hθ : θ ≤ 1/8) (hf : AnalyticAt ℝ f x)
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {C K τ U : ℝ}
    (hC : 1 ≤ C) (hK : 4*C ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hU : 0 < U) (hU₁ : U ≤ 1)
    (bin : EllipticRadialBin) (hb : let w := ellipticNormalCoordinates g f x
      let h := ellipticMeasuredHarmonics p w
      bin.centeredBounds C τ U (ellipticMeasuredRadialParameter w) (h 0) (h 1) (h 2) (h 3)) :
    ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε → ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
      ellipticMeasuredRows f z ∈ bin.window (EllipticCubicFrame.normal (D:=4*C+1)) K τ U Δ := by
  let w := ellipticNormalCoordinates g f x
  obtain ⟨hg,hg',_⟩ := H.parameter_bounds hθ
  have hγ : 0 < w 0 := by linarith only [hg]
  obtain ⟨_,h₂,h₃,h₄,hr⟩ := elliptic_measured_coefficient_bounds p hγ hg'
  have hu := pow_le_one₀ hU.le hU₁ (n:=2)
  have hCn := zero_le_one.trans hC
  have htwo {v : ℝ} (hv : 0 ≤ v) : C*v ≤ 2*C*v := mul_le_mul_of_nonneg_right (by linarith) hv
  have hrad {a : ℝ} (h : |ellipticMeasuredRadialParameter w| ≤ C*a) : |w 11| ≤ 2*C*a :=
    hr.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm)
  cases bin with
  | small =>
    obtain ⟨ha,_,hH,hc,hk⟩ := hb
    have H' := raw_window_at_center H hP hθ hf hC hK hτ hτ (mul_pos hτ (sq_pos_of_pos hU)) (sq_pos_of_pos hU)
      hτ₁ hτ₁ (mul_le_one₀ hτ₁ (sq_nonneg _) hu) hu
      ⟨h₄.trans (hk.trans (htwo hτ.le)),h₃.trans (hc.trans (htwo hτ.le)),
        h₂.trans (hH.trans ((mul_assoc ..).le.trans (htwo (by positivity)))),hrad ha⟩
    simpa only [EllipticRadialBin.window,←mul_assoc] using H'
  | positive =>
    let β := EllipticRadialBin.factor τ U
    have hβ : 0 < β := lt_min zero_lt_one (div_pos hτ (pow_pos hU _))
    have hβ₁ : β ≤ 1 := min_le_left ..
    obtain ⟨ha,_,hH,hc,hk⟩ := hb
    have bounds {v : ℝ} (hv : 0 ≤ v) : C*τ*v*β ≤ 2*C*(τ*v*β) := by
      calc _ = C*(τ*v*β) := by ring
           _ ≤ _ := htwo (by positivity)
    have H' := raw_window_at_center H hP hθ hf hC hK (mul_pos hτ hβ) (mul_pos (mul_pos hτ hU) hβ)
      (mul_pos (mul_pos hτ (sq_pos_of_pos hU)) hβ) (sq_pos_of_pos hU)
      (mul_le_one₀ hτ₁ hβ.le hβ₁) (mul_le_one₀ (mul_le_one₀ hτ₁ hU.le hU₁) hβ.le hβ₁)
      (mul_le_one₀ (mul_le_one₀ hτ₁ (sq_nonneg _) hu) hβ.le hβ₁) hu
      ⟨h₄.trans (hk.trans ((mul_assoc ..).le.trans (htwo (by positivity)))),
       h₃.trans (hc.trans (bounds hU.le)),h₂.trans (hH.trans (bounds (sq_nonneg _))),hrad ha⟩
    simpa only [EllipticRadialBin.window,β,←mul_assoc] using H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
