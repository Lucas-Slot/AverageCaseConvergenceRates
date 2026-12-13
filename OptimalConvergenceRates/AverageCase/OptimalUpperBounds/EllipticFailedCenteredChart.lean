import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedRadialWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredLocalMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredRadiusEnlargement
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredModelRepair

/-! A failed near-round centered analytic chart has sharp harmonic widths,
small repair height, and failed quadratic growth at one common radial scale. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_failed_centered_chart {D b : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ K ≥ B, ∃ ε : ℝ, 0 < ε ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k : ℂ), |a| ≤ D*(τ^(1/5:ℝ))^2 → ‖l‖ ≤ D*τ →
      ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      (¬∃ s ≤ 37, LocalSquareFactors P.f b 0 K s) →
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ B*ρ^2 ∧ ρ^5 ≤ B*τ ∧
        (match bin with | .small => ρ = Real.sqrt τ | .positive => 0 < a ∧ ρ = Real.sqrt a) ∧
        ∀ U : ℝ, ρ ≤ U → U ≤ 2*ρ → K*τ*U^3 ≤ 1 ∧ bin.admissible K τ U ∧
          bin.centeredBounds K τ U a l H c k ∧
          (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f b h K m) ∧
          ¬ HasQuadraticGrowth (fun v ↦ (P.f (realSlice (WithLp.ofLp v))).re)
            (tiltSamplingDisk (K*U)) (K*τ*U^3) 0 := by
  let t := max 1 b
  have ht : 1 ≤ t := le_max_left ..
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨E,δ₀,hE,hδ₀,minimum⟩ := elliptic_centered_local_minimum hD
  obtain ⟨C,δ₁,J,hC,hδ₁,hJ,windows⟩ := elliptic_failed_radial_windows (by linarith only [ht] : 1 ≤ 4*t) hD hE
  have hC₀ := zero_lt_one.trans_le hC
  let D' := max D (max (C^2) (D*C))
  have hDD : D ≤ D' := le_max_left ..
  have hCD : C^2 ≤ D' := (le_max_left ..).trans (le_max_right ..)
  have hcD : D*C ≤ D' := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨M,hM,repair⟩ := elliptic_centered_model_repair (b:=b) (hD.trans hDD) (by linarith only [hC] : 1 ≤ 32*C)
  obtain ⟨δ₂,hδ₂,scale⟩ := elliptic_small_parent_scale hD₀.le zero_lt_one
    (by norm_num : (0:ℝ)<1) (by linarith only [ht] : 0<64*t)
  let B := max M (max J (16*C))
  have hCM : 16*C ≤ B := (le_max_right ..).trans (le_max_right ..)
  have hCB : C ≤ B := (by linarith only [hC] : C ≤ 16*C).trans hCM
  refine ⟨B,hC.trans hCB,?_⟩
  intro K hBK
  have hCK := hCM.trans hBK
  have hK := hC₀.trans_le (hCB.trans hBK)
  obtain ⟨δ₃,hδ₃,Hr⟩ := repair K ((le_max_left ..).trans hBK)
  let ε := min δ₀ (min δ₁ (min δ₂ (min δ₃ (min 1 (min (1/(2*D)) (min (1/(32*C)) (1/K)))))))
  refine ⟨ε,lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min zero_lt_one
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))),?_⟩
  intro P p hp τ hτ hτε hr hk hlow h₅ d a l H c T k ha hl hH hc hT hk' hjet hfail
  have t₁ := hτε.trans (min_le_right ..)
  have t₂ := t₁.trans (min_le_right ..)
  have t₃ := t₂.trans (min_le_right ..)
  have t₄ := t₃.trans (min_le_right ..)
  have t₅ := t₄.trans (min_le_right ..)
  have t₆ := t₅.trans (min_le_right ..)
  have hτ₁ := t₄.trans (min_le_left ..)
  have hτ₂ : τ^2 ≤ τ := by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁]
  have hτD := (le_div_iff₀ (by positivity : 0<2*D)).mp (t₅.trans (min_le_left ..))
  have hτC := (le_div_iff₀ (by positivity : 0<32*C)).mp (t₆.trans (min_le_left ..))
  have hτK := (le_div_iff₀ hK).mp (t₆.trans (min_le_right ..))
  have hL := (scale hτ (t₂.trans (min_le_left ..)) (le_rfl : (0:ℝ)≤0)
    (by simpa only [zero_pow (by decide : 5≠0),one_mul] using hτ.le) P.radius_pos hr).2
  have hpow : (τ^(1/5:ℝ))^5=τ := by rw [← Real.rpow_natCast,← Real.rpow_mul hτ.le]; norm_num
  obtain ⟨v,hv,hm⟩ := minimum P hp (Real.rpow_pos_of_pos hτ _) hpow hτ (hτε.trans (min_le_left ..))
    hr hk h₅ d a l H c T k ha hl hH hc hT hk' hjet
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hρτ,hadm,hbound,hbin⟩ := windows P hp hτ (t₁.trans (min_le_left ..))
    hr hk hlow h₅ d a l H c T k v hH hc hT hk' hjet hv hm (fun ⟨s,hs,H⟩ ↦
      hfail ⟨s,hs.trans (by decide),H.mono (by linarith only [le_max_right 1 b] : b ≤ 4*t/4)
        (((le_max_left ..).trans (le_max_right ..)).trans hBK)⟩)
  have hρhalf : ρ ≤ 1/2 := le_of_pow_le_pow_left₀ (by decide : 5≠0) (by norm_num)
    (by linarith only [hρτ,hτC])
  refine ⟨bin,ρ,hρ,hρhalf,hτρ.trans (mul_le_mul_of_nonneg_right hCB (sq_nonneg _)),
    hρτ.trans (mul_le_mul_of_nonneg_right hCB hτ.le),hbin,?_⟩
  intro U hρU hUρ
  have hU := hρ.trans_le hρU
  have hU₁ : U ≤ 1 := by linarith only [hUρ,hρhalf]
  have hUτ : U^5 ≤ (32*C)*τ := by nlinarith only [pow_le_pow_left₀ hU.le hUρ 5,hρτ]
  have hτU : τ ≤ (32*C)*U^2 := hτρ.trans (mul_le_mul (by linarith only [hC₀] : C ≤ 32*C)
    (pow_le_pow_left₀ hρ.le hρU 2) (sq_nonneg _) (by positivity))
  have hadm' : bin.admissible K τ U := by
    cases bin with
    | positive => trivial
    | small =>
      obtain ⟨_,hs⟩ := hadm
      exact ⟨hU₁,by nlinarith only [pow_le_pow_left₀ hU.le hUρ 2,hs,mul_le_mul_of_nonneg_right hCK hτ.le,mul_nonneg hC₀.le hτ.le]⟩
  obtain ⟨r₀,r₁,r₂,r₃⟩ := EllipticRadialBin.centeredBounds_repair_rows hC hτ.le hτ₁ hρ hρ₁ hρU hτρ hbound
  have hdj (j : ℕ) := mul_le_mul_of_nonneg_right hCD (pow_nonneg hU.le j)
  have hρ₂ : ρ^2 ≤ ρ := by nlinarith only [mul_le_of_le_one_right hρ.le hρ₁]
  have hTU : ‖T‖ ≤ D'*U := by
    calc _ ≤ D*τ := hT.trans (mul_le_mul_of_nonneg_left hτ₂ hD₀.le)
         _ ≤ D*(C*ρ^2) := mul_le_mul_of_nonneg_left hτρ hD₀.le
         _ = (D*C)*ρ^2 := by ring
         _ ≤ D'*U := mul_le_mul hcD (hρ₂.trans hρU) (sq_nonneg _) (hD₀.le.trans hDD)
  have h₀ : (P.f 0).re ≤ D := by
    have H := (le_abs_self _).trans (hlow 0 0 (by simp))
    simpa only [Fin.val_zero,directionalCoeff,hp.coeff_zero] using H
  have htail : P.K/(P.L:ℝ)^2 ≤ D'*τ := calc
    _ ≤ 2*P.K/(P.L:ℝ)^2 := by rw [mul_div_assoc]; linarith only [div_nonneg P.bound_nonneg (sq_nonneg (P.L:ℝ))]
    _ ≤ D*τ^2 := hk
    _ ≤ D'*τ := mul_le_mul hDD hτ₂ (sq_nonneg _) (hD₀.le.trans hDD)
  have hPL : 128*t ≤ (P.L:ℝ) := calc
    128*t = (64*t)*2 := by ring
    _ ≤ (P.L:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hL
  obtain ⟨hheight,hexact⟩ := Hr P hp hPL hτ hU
    (t₃.trans (min_le_left ..)) hτU hUτ (h₀.trans hDD)
    (fun x hx ↦ (h₅ x hx).trans (mul_le_mul_of_nonneg_right hDD hτ.le)) htail d a l H c T k
    (r₀.trans (hdj 2)) (r₁.trans (hdj 3)) (r₂.trans (hdj 2)) (r₃.trans (mul_le_mul_of_nonneg_right hCD hU.le))
    hTU (by linarith only [hk',hτD]) hjet
  refine ⟨?_,hadm',EllipticRadialBin.centeredBounds_enlarge hC₀.le hCK hτ.le hρ hρU hUρ hbound,
    hheight,fun h ↦ hfail (hexact h)⟩
  exact (mul_le_of_le_one_right (mul_nonneg hK.le hτ.le) (pow_le_one₀ hU.le hU₁)).trans
    (by linarith only [hτK])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
