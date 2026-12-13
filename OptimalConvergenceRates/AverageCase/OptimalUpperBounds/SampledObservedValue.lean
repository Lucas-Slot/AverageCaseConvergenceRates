import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRawSublevel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawObservedValue

/-! # The common physical objective on one shell of sampled flags

The soft radius and hard Hessian cutoff depend on the lower shell endpoint.
The same measured objective therefore represents every admissible stationary
section in that shell, even when the hard normalization varies. -/

noncomputable section

open Set Metric OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem SampledPlanarResidual.rawObservedValue_shell
    {h d : ℕ} (hd : 3 ≤ 2 * d) {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
    {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {l k : ℝ} (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2 * l) (hk : 0 ≤ k)
    (hkR : 16 * k ≤ R) (hR : 0 < R) (hkH : k < H / 2) (x : Fin 2 → ℝ)
    (hx : ‖x‖ ≤ k) (hxt : ‖x‖ < t)
    (hw : J * (P.r / a + ‖x‖) ^ 2 ≤ k)
    (hh : 16 * ((2 * ((1 + h : ℕ) : ℝ) + 1) * (J * (P.r / a + ‖x‖) ^ 2) ^ 2) ≤ k ^ 2) :
    let m := 2 / (δ ^ 2 * a ^ 4)
    let g := packedFlagJet (h := h) (fullProjectiveJet p U F).val
    rawObservedValue p U F (fderiv ℝ (fderiv ℝ g) 0) ((δ * a) • x)
      (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) =
      (S.b (realSlice x)).re / m + spherePolyMin F.toMvPolynomial := by
  intro m g
  have hm : 0 < m := by dsimp [m]; positivity
  let W := (2 * ((1 + h : ℕ) : ℝ) + 1) * (J * (P.r / a + ‖x‖) ^ 2) ^ 2
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ha₄ : a ^ 4 ≤ 16 * l ^ 4 := (pow_le_pow_left₀ ha.le hal 4).trans_eq (by ring)
  have he : m * (δ ^ 2 * l ^ 4 * k ^ 2 / 2) = l ^ 4 * k ^ 2 / a ^ 4 := by
    dsimp [m]; field_simp
  have hmin : W ≤ m * (δ ^ 2 * l ^ 4 * k ^ 2 / 2) := by
    rw [he, le_div_iff₀ (pow_pos ha 4)]
    calc W * a ^ 4 ≤ W * (16 * l ^ 4) := mul_le_mul_of_nonneg_left ha₄ hW
         _ = l ^ 4 * (16 * W) := by ring
         _ ≤ l ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_left hh (by positivity)
  have hmax : m * (δ ^ 2 * l ^ 4 * k ^ 2 / 2) ≤ k ^ 2 := by
    rw [he, div_le_iff₀ (pow_pos ha 4), mul_comm (k ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hla 4) (sq_nonneg _)
  have hsc : δ * a * (8 * k) ≤ δ * l * R := by
    calc _ ≤ δ * (2 * l) * (8 * k) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hal hδ.le) (by positivity)
         _ = δ * l * (16 * k) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hkR (by positivity)
  apply rawObservedValue_eq
  intro b
  refine (S.rawSectionSublevel_iff hd x hk hx hxt (by linarith) hkH hw hsc
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hla hδ.le) hR.le) hmin hmax b).trans ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ hm, mul_comm (b - spherePolyMin _)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
