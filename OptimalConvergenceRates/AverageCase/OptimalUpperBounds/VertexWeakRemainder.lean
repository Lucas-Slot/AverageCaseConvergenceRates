import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexShearCoordinates

/-! The weak Taylor polynomial under the rectangular shear. Keeping its quadratic
coefficient in the pencil leaves a constant and a linear term which both gain
a factor of the rectangular scale. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexWeakResidual (c : ℕ → ℕ → ℝ) (Y : BidiskWiener) : BidiskWiener :=
  c 0 1 • Y+c 0 3 • wienerPow Y 3+c 0 4 • wienerPow Y 4+c 0 5 • wienerPow Y 5

theorem vertexWeakResidual_bound (c : ℕ → ℕ → ℝ) (Y : BidiskWiener) {T : ℝ} (hT : 1 ≤ T)
    (hY : ‖Y‖ ≤ T) : ‖vertexWeakResidual c Y‖ ≤
      |c 0 1| *T+(|c 0 3|+|c 0 4|+|c 0 5|)*T^5 := by
  have H (k : ℕ) (hk : k ≤ 5) :
      ‖c 0 k • wienerPow Y k‖ ≤ |c 0 k| *T^5 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((wienerPow_bound ..).trans ((pow_le_pow_left₀ (norm_nonneg _) hY _).trans
      (pow_le_pow_right₀ hT hk))) (abs_nonneg _)
  have H₁ : ‖c 0 1 • Y‖ ≤ |c 0 1| *T := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
  unfold vertexWeakResidual
  grw [norm_add_le,norm_add_le,norm_add_le,H₁,H 3 (by decide),H 4 (by decide),H 5 le_rfl]
  ring_nf <;> exact le_rfl

theorem vertexWeakResidual_eval (c : ℕ → ℕ → ℝ) (Y : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let y := wienerEval Y z
    wienerEval (vertexWeakResidual c Y) z =
      (c 0 1 : ℂ)*y+(c 0 3 : ℂ)*y^3+(c 0 4 : ℂ)*y^4+(c 0 5 : ℂ)*y^5 := by
  dsimp only
  rw [← wienerCharacter_eval _ hz (vertexWeakResidual c Y)]
  simp only [vertexWeakResidual,map_add,map_smul,wienerCharacter_eval,wienerPow_eval _ hz,Complex.real_smul]

def vertexQuadraticCross (δ γ s d : ℝ) : BidiskWiener :=
  let S := vertexTranslation s d
  δ • (γ^2 • wienerPow S 2-(8*γ) • wienerShift (0,1) S)

theorem vertexQuadraticCross_bound (δ s d : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let B := |s|+4*|d|
    ‖vertexQuadraticCross δ γ s d‖ ≤ |δ| *(γ^2*B^2+8*γ*B) := by
  intro B
  let S := vertexTranslation s d
  have hS : ‖S‖ ≤ B := vertexTranslation_norm s d
  have h₁ := (wienerPow_bound S 2).trans (pow_le_pow_left₀ (norm_nonneg _) hS 2)
  have h₂ : ‖wienerShift (0,1) S‖ ≤ B := ((wienerShift (0,1)).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _)).trans hS)
  change ‖δ • (γ^2 • wienerPow S 2-(8*γ) • wienerShift (0,1) S)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sub_le ..).trans
  simp only [norm_smul,Real.norm_of_nonneg (sq_nonneg γ),Real.norm_of_nonneg (by positivity : 0 ≤ 8*γ)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem vertexQuadraticCross_eval (δ γ s d : ℝ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let S := wienerEval (vertexTranslation s d) z
    wienerEval (vertexQuadraticCross δ γ s d) z =
      (δ : ℂ)*((γ : ℂ)^2*S^2-8*γ*z.2*S) := by
  intro S
  rw [← wienerCharacter_eval _ hz,vertexQuadraticCross,map_smul,map_sub,map_smul,map_smul,
    wienerCharacter_eval,wienerCharacter_eval,wienerPow_eval _ hz,wienerEval_shift _ _ hz]
  simp [Complex.real_smul,bidiskMonomial,S,mul_assoc]

def vertexContactError (a γ T : ℝ) (c : ℕ → ℕ → ℝ) (U V : BidiskWiener) : BidiskWiener :=
  let s := vertexShearOffset a c
  let d := vertexShearSlope a c
  let Y := vertexOrdinate γ s d
  (γ^2*a) • (vertexWeakResidual c Y+c 0 2 • wienerPow Y 2)+vertexTailPullback a γ T s d U V

def vertexTransverseError (a γ T : ℝ) (c : ℕ → ℕ → ℝ) (U V : BidiskWiener) : BidiskWiener :=
  let s := vertexShearOffset a c
  let d := vertexShearSlope a c
  let Y := vertexOrdinate γ s d
  (γ^2*a) • vertexWeakResidual c Y+vertexQuadraticCross (a*c 0 2) γ s d+
    (32*γ*vertexNeck a c) • seriesMonomial (1,1)+vertexTailPullback a γ T s d U V

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
