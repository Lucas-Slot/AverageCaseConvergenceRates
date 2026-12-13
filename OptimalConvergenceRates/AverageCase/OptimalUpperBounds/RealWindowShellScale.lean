import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowCost

/-! # Physical cost of a real-well window on a signed shell

The input integrals use the twelve signed Taylor outputs and the two real slopes.
The physical height, joint Jacobian, retained flag volume, and two grid counts all
enter before canceling the volume swept out by the sampled flag. -/

noncomputable section

open Set Real MeasureTheory
open scoped ENNReal Classical
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realWindowMomentCoefficient (two : Bool) (D B P K s : ℝ) : ℝ :=
  if two then 512000 * (2 * P) ^ 2 * D * (6 * D) ^ 4 * (B + 1) ^ 2 * B ^ 4 * K / s ^ 4
  else 409600 * P * D ^ 2 * (6 * D) ^ 4 * (B + 1) ^ 2 * B ^ 4 * K

theorem realWindowMoment_eq (two : Bool) (D B P K τ s : ℝ) :
    realWindowMoment two D B P K τ 1 s = realWindowMomentCoefficient two D B P K s *
      (2 * D + 2 * log τ⁻¹) * τ ^ 13 := by
  cases two <;> simp [realWindowMoment, realWindowMomentCoefficient] <;> ring

private theorem density_eq {C δ r α j L : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hr : 0 < r) (hj : 0 < j) :
    signedJointDensity C δ r j (α ^ 2) L =
      ENNReal.ofReal (C * ((2 ^ 12 * δ ^ 14)⁻¹ * 2) * (δ ^ 2 / 4)) *
      ENNReal.ofReal (r ^ 16 * α ^ 28 * j ^ 20 * L ^ 6) := by
  unfold signedJointDensity
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- All four spatial powers of the physical height and all sixteen powers of the
micro-scale in the two Jacobians are included. The two grids together cost `j⁻²`. -/
theorem real_well_shell_scale (h : ℕ) {r l α j : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hj : 0 < j) (L C : ℝ) :
    j⁻¹ ^ 2 * (α ^ 2 * r ^ 4 * L ^ 4) * (r ^ 16 * α ^ 28 * j ^ 20 * L ^ 6) *
      (L ^ 10 * (r ^ (4 + 4 * h) * l ^ (10 + h)) * (l * (r / (l * j))) *
        (C * L * r / (l * α * j ^ 3)) ^ 13) =
      (r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32 * α ^ 17 * j ^ 11 * (L / j) ^ 33 * C ^ 13 := by
  rw [pow_add r 4, pow_add r 6, pow_add l 10]
  field_simp

/-- Budget after dividing out the two-dimensional center-thickening area. -/
def realWindowCostCoefficient {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (C δ F Kf B₀ H η ε θ D B P K s τ : ℝ) : ℝ :=
  let v := min (1 / 2) (η / (16 * (D + 1)))
  let e := retainedFlagEmbedding (h := h) hd
  (δ ^ 2 / 2) * (C * ((2 ^ 12 * δ ^ 14)⁻¹ * 2) * (δ ^ 2 / 4)) *
    ((2 * Kf) ^ Fintype.card {i // i ∉ range e} * (2 * F) ^ Fintype.card (MixedComplementFlagSlot h)) *
    (10 * (4 * (max 1 B₀) ^ 2) * (H / v ^ 5 * ε) * (1 + log θ⁻¹)) *
    (realWindowMomentCoefficient two D B P K s * (2 * D + 2 * log τ⁻¹))

set_option maxHeartbeats 1600000 in
-- Normalizing the measured window unfolds the nonlinear and slope Jacobians together.
/-- The measured real-well term, in physical height units and including both grid counts.
The right-hand side carries the actual flag-sampling powers and exponent 32. -/
theorem signed_real_window_shell {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (e R : ℝ)
    {r l α j L C δ F Kf B₀ H η χ θ D B P K s T ξ : ℝ}
    (hr : 0 < r) (hl : 0 < l) (hα : 0 < α) (hj : 0 < j) (hL : 0 < L)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hF : 0 ≤ F) (hKf : 0 ≤ Kf)
    (hB₀ : 0 ≤ B₀) (hH : 0 < H) (hη : 0 < η) (hχ : 0 < χ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hs : 0 < s) (hT : 0 < T) (hξ : 0 ≤ ξ) :
    let τ := T * L * r / (l * α * j ^ 3)
    let ε := χ * (r / (l * j))
    let v := min (1 / 2) (η / (16 * (D + 1)))
    let Y := retainedFlagWindow h hd r l F Kf
    let amp := δ ^ 2 / 2 * (α ^ 2 * r ^ 4 * L ^ 4)
    τ ≤ 1 → B * τ ^ 2 ≤ η / 4 → θ ≤ H / v ^ 5 * ε →
      ENNReal.ofReal (j⁻¹ ^ 2 * amp) * signedJointDensity C δ r j (α ^ 2) L *
        (∫⁻ v, mixedRealWellHeight hd two denom j e H l B₀ ε η D B P K R τ ξ s Y
          (signedMixedOutput h hd L v)) ≤
        ENNReal.ofReal (ξ ^ 2) *
          ENNReal.ofReal (realWindowCostCoefficient (h := h) hd two C δ F Kf B₀ H η χ θ D B P K s τ *
            ((r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32 * α ^ 17 * j ^ 11 *
              (L / j) ^ 33 * T ^ 13)) := by
  intro τ ε v Y amp hτ₁ hsh hmix
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hv : 0 < v := lt_min (by norm_num) (div_pos hη (by positivity))
  have hY : MeasurableSet Y := measurableSet_Icc
  have hwin := signed_real_well_height_mean hd two denom j e hD hB hP hK hτ hτ₁
    hξ hs hL hl hB₀ hH hη hε hθ hθ₁ hsh hY (R := R) hmix
  apply (mul_le_mul_of_nonneg_left hwin bot_le).trans_eq
  let f := (2 * Kf) ^ Fintype.card {i // i ∉ range (retainedFlagEmbedding (h := h) hd)} *
    (2 * F) ^ Fintype.card (MixedComplementFlagSlot h)
  let m := realWindowMomentCoefficient two D B P K s
  have hm : 0 ≤ m := by cases two <;> simp [m, realWindowMomentCoefficient] <;> positivity
  have hlog : 0 ≤ log τ⁻¹ := log_nonneg ((one_le_inv₀ hτ).mpr hτ₁)
  have htlog : 0 ≤ log θ⁻¹ := log_nonneg ((one_le_inv₀ hθ).mpr hθ₁)
  have hvol : volume Y = ENNReal.ofReal (f * r ^ (4 + 4 * h) * l ^ (10 + h)) :=
    retained_flag_window_volume h hd hr.le hl.le hF hKf
  have hf : 0 ≤ f := by dsimp [f]; positivity
  rw [hvol, realWindowMoment_eq, density_eq hC hδ hr hj]
  change ENNReal.ofReal (j⁻¹ ^ 2 * amp) * (_ * _) *
    (ENNReal.ofReal (ξ ^ 2) * (ENNReal.ofReal (L ^ 10) *
      (ENNReal.ofReal (f * r ^ (4 + 4 * h) * l ^ (10 + h)) *
        (10 * ENNReal.ofReal (l * (4 * (max 1 B₀) ^ 2) * (H / v ^ 5 * ε) * (1 + log θ⁻¹)) *
          ENNReal.ofReal (m * (2 * D + 2 * log τ⁻¹) * τ ^ 13))))) = _
  have hamp : 0 ≤ amp := by dsimp [amp]; positivity
  rw [← ENNReal.ofReal_ofNat (n := 10)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  let scale := j⁻¹ ^ 2 * (α ^ 2 * r ^ 4 * L ^ 4) * (r ^ 16 * α ^ 28 * j ^ 20 * L ^ 6) *
      (L ^ 10 * (r ^ (4 + 4 * h) * l ^ (10 + h)) * (l * (r / (l * j))) * τ ^ 13)
  have hscale := real_well_shell_scale h (r := r) hl hα hj L T
  rw [← hscale]
  change _ = ξ ^ 2 * (((δ ^ 2 / 2) * _ *
      f * (10 * (4 * (max 1 B₀) ^ 2) * (H / v ^ 5 * χ) * (1 + log θ⁻¹)) *
      (m * (2 * D + 2 * log τ⁻¹))) * scale)
  dsimp only [amp, ε, scale]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
