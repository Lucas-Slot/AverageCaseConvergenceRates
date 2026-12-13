import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalRawParent

/-! The sharp bounds in the quartic's normal frame imply the Taylor bounds
and elliptic lower estimate needed for repair on an ordinary sampling disk. -/

noncomputable section

open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem EllipticAngularParent.raw_repair_rows {f x w D τ A} (J : EllipticAngularParent f x w D τ A)
    {C ρ U : ℝ} (hC : 1 ≤ C) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hρU : ρ ≤ U) (hτρ : τ ≤ C*ρ^2) (hs : |w 1| ≤ 1) (hd : |w 2| ≤ 2) (hd₀ : 1/2 < w 2)
    (hγ : 1/8 ≤ w 0) (hγ' : w 0 ≤ 1) (bin : EllipticRadialBin)
    (hk : ‖ellipticMeasuredHarmonics J.series w 3‖ ≤ 1/2)
    (hw : let h := ellipticMeasuredHarmonics J.series w
      bin.centeredBounds C τ ρ (ellipticMeasuredRadialParameter w) (h 0) (h 1) (h 2) (h 3)) :
    let p := vertexFrameSeries J.series ![1,0] ![w 1,w 2]
    (∀ j ∈ Set.Icc 1 4, ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 →
      |directionalCoeff p (realSlice y) j| ≤ (1024*C^2)*U^(4-j)) ∧
    ∀ y : Fin 2 → ℝ, (1/20736)*ellipticRadius y^4 ≤ directionalCoeff p (realSlice y) 4 := by
  intro p
  let g := w 0
  let a := ellipticMeasuredRadialParameter w
  let h := ellipticMeasuredHarmonics J.series w
  let q := ((g⁻¹:ℝ):ℂ) • J.series
  have hg : 0 < g := by dsimp [g]; linarith only [hγ]
  have hU := hρ.trans_le hρU
  obtain ⟨ha,hl,hH,hc⟩ := EllipticRadialBin.centeredBounds_repair_rows hC hτ hτ₁ hρ hρ₁ hρU hτρ hw
  obtain ⟨hrow,hpos⟩ := elliptic_centered_model_row_bounds q (g⁻¹*(J.parent.f 0).re-a^2) a
    (h 0) (h 1) (h 2) 0 (h 3) (one_le_pow₀ hC) hU.le ha hl hH hc
    (by rw [norm_zero]; positivity) hk (J.centered_model hg.ne')
  have hj (y : Fin 2 → ℝ) (i : ℕ) : directionalCoeff p (realSlice y) i =
      g*directionalCoeff q (realSlice (ellipticNormalFromRaw (w 1) (w 2) y)) i := by
    rw [elliptic_frame_raw_direction,elliptic_scaled_direction,←mul_assoc,mul_inv_cancel₀ hg.ne',one_mul]
  constructor
  · intro j hj' y hy
    rw [hj,abs_mul,abs_of_pos hg]
    apply (mul_le_of_le_one_left (abs_nonneg _) hγ').trans
    have hh := elliptic_directional_on_double q j (hrow j hj') _
      ((elliptic_normal_from_raw_norm hs hd y).trans (by linarith only [hy]))
    apply hh.trans
    have hz : (2:ℝ)^j ≤ 16 := (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hj'.2).trans_eq (by norm_num)
    calc (2:ℝ)^j * (64*C^2*U^(4-j)) = ((2:ℝ)^j*(64*C^2))*U^(4-j) := by ring
         _ ≤ (16*(64*C^2))*U^(4-j) := by gcongr
         _ = _ := by ring
  · intro y
    rw [hj]
    let v := ellipticNormalFromRaw (w 1) (w 2) y
    have H := pow_le_pow_left₀ (ellipticRadius_nonneg y) (elliptic_radius_from_raw hs hd₀ y) 4
    change ellipticRadius y^4 ≤ (6*ellipticRadius v)^4 at H
    have H' := mul_le_mul_of_nonneg_left (hpos v) hg.le
    have Hγ := mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ (1/2:ℝ)*ellipticRadius v^4)
    change (1/8:ℝ)*_ ≤ g*_ at Hγ
    change _ ≤ g*directionalCoeff q (realSlice v) 4
    nlinarith only [H,H',Hγ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
