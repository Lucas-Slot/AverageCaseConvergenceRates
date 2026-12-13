import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureBlockVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTiltMultiplier
import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry

/-! An actual pure quadratic, cubic or quartic Taylor direction in the
original sampled projective frame restricts in the exact soft coordinates
to its homogeneous polynomial times a common rational factor. -/

noncomputable section
open Set Metric Complex Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def pureSoftJet {h d j : ℕ} (hj : j ≤ 2*d) (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j) :
    JetSpace (3+h) (2*d) :=
  ⟨rename (softFlagEmbedding h) A, (mem_restrictTotalDegree _ _ _).mpr (hA.rename_isHomogeneous.totalDegree_le.trans hj)⟩

theorem pure_soft_variation {h d j : ℕ} (hd : 1 ≤ 2*d) (hj : j ≤ 2*d)
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j)
    (x v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)
    let z := packFlagReal v w
    let y := E z
    let D := rationalDenominator d p U
    let D' := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries _ ℝ)
    let κ := physicalTiltMultiplier d p (U y)
    let S := (fullProjectiveJet p U).symm (pureSoftJet hj A hA)
    realSlice z + tiltError d (univ.map (softFlagEmbedding h)) p (complexFrame (E.trans U)) (realSlice z) =
      realSlice (packFlagReal x w) →
      κ^j * affineProjectiveValue S (p+U y) = (δ*a)^j * eval x A * (eval y D'/eval y D) := by
  intro E z y D D' κ S he
  have he' : κ • v = x := (packFlagReal_injective
    ((physical_tilt_multiplier hd p (E.trans U) v w).symm.trans he)).1
  have hsoft (i : Fin 2) : y (softFlagEmbedding h i) = (δ*a)*v i := by
    change E z (softFlagEmbedding h i) = _
    rw [coordinateBlockFrame_soft]
    simp [z,packFlagReal,reindexFlag,softFlagEmbedding]
  have hpoly := pure_projective_block_value hj p U (pureSoftJet hj A hA) hA.rename_isHomogeneous y
  have hev : eval y (pureSoftJet hj A hA).val = (δ*a)^j*eval v A := by
    change eval y (rename (softFlagEmbedding h) A) = _
    rw [eval_rename]
    change eval (fun i ↦ y (softFlagEmbedding h i)) A = _
    simp only [hsoft,eval_scaled_argument hA]
  have hx : eval x A = κ^j*eval v A := by rw [←he']; exact eval_scaled_argument hA v κ
  change κ^j * affineProjectiveValue ((fullProjectiveJet p U).symm (pureSoftJet hj A hA)) (p+U y) = _
  rw [hpoly,hev,hx]
  dsimp only [D,D']
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
