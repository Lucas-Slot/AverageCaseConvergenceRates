import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedInverse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares

/-! Rotating the two soft coordinates after halving the physical parameter multiplies the
normalized objective by four. A certificate in that chart gives a certificate on the
original physical cap with the same number of factors. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticSoftMap (T : ChartFrame 2) := (1 / 2 : ℂ) • complexFrame T

theorem quarticSoftMap_real (T : ChartFrame 2) (x : Fin 2 → ℝ) :
    quarticSoftMap T (realSlice x) = realSlice ((1 / 2 : ℝ) • T x) := by
  change (1 / 2 : ℂ) • complexFrame T (realSlice x) = _
  rw [complexFrame_real, ← realSlice_scale]
  norm_num

theorem quarticSoftMap_norm (i : Fin 5) (z : Fin 2 → ℂ) :
    ‖quarticSoftMap (quarticTestRotation i) z‖ ≤ ‖z‖ := by
  have H := (quarticTestRotation_complex_bound i z).1
  change ‖(1 / 2 : ℂ) • complexFrame _ z‖ ≤ _
  rw [norm_smul]
  norm_num
  linarith only [H]

theorem quartic_rotated_factors {f : (Fin 2 → ℂ) → ℂ} {r η B : ℝ} {k : ℕ} (i : Fin 5)
    (H : LocalSquareFactors (fun z ↦ 4 * f (quarticSoftMap (quarticTestRotation i) z))
      (4 * r) η B k) : LocalSquareFactors f r (η / 4) (B / 4) k := by
  let T := quarticTestRotation i
  let L := (2 : ℂ) • complexFrame T.symm
  have hinv (z : Fin 2 → ℂ) : quarticSoftMap T (L z) = z := by
    change (1 / 2 : ℂ) • complexFrame T ((2 : ℂ) • complexFrame T.symm z) = z
    rw [map_smul, smul_smul, show complexFrame T (complexFrame T.symm z) = z from
      complexFrame_symm_apply T.symm z]
    norm_num
  have hb (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) : ‖L z‖ ≤ 4 * r := by
    change ‖(2 : ℂ) • complexFrame T.symm z‖ ≤ _
    rw [norm_smul, Complex.norm_ofNat]
    linarith only [(quarticTestRotation_complex_bound i z).2, hz]
  have hl (x : Fin 2 → ℝ) : L (realSlice x) = realSlice ((2 : ℝ) • T.symm x) := by
    change (2 : ℂ) • complexFrame T.symm (realSlice x) = _
    rw [complexFrame_real, ← realSlice_scale]
    norm_num
  have H' := H.pullback (g := fun z ↦ (4 : ℂ) * f z) L (fun z _ ↦ L.analyticAt z) hb
    (fun x _ ↦ ⟨(2 : ℝ) • T.symm x, hl x, by rw [← hl, hinv]⟩)
  have hc := H'.rescale_amplitude (f := f) (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    (fun x _ ↦ by push_cast; simp <;> ring)
  simpa only [one_mul, one_div, mul_comm (4⁻¹ : ℝ), ← div_eq_mul_inv] using hc

theorem SampledPlanarResidual.lift_rotated_quartic_factors {h d k : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (i : Fin 5) {η C : ℝ}
    (hc : LocalSquareFactors (fun z ↦ 4 * S.b (quarticSoftMap (quarticTestRotation i) z))
      ((4 * Q) * (P.r / a)) η C k) :
    let m := 2 / ((δ / 2)^2 * a^4)
    LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * P.r) (m⁻¹ * η)
      (max (2 * B) (m⁻¹ * max C (2 * (2 * H)^2))) (k + 2 * (1 + h)^2 + ((3 + h) - 2)) := by
  intro m
  rw [mul_assoc] at hc
  have H' := S.lift_factors (quartic_rotated_factors i hc)
  let μ := 2 / (δ^2 * a^4)
  have hm : m⁻¹ = μ⁻¹ / 4 := by dsimp [m, μ]; rw [inv_div, inv_div]; ring
  have hmax : max (C / 4) (2 * H^2) = (1 / 4 : ℝ) * max C (2 * (2 * H)^2) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 1 <;> ring
  rw [hm, show μ⁻¹ / 4 * η = μ⁻¹ * (η / 4) by ring,
    show μ⁻¹ / 4 * max C (2 * (2 * H)^2) = μ⁻¹ * max (C / 4) (2 * H^2) by rw [hmax]; ring]
  exact H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
