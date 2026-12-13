import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalMonomialResponse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryCoefficientRows

/-! Identification of a normalized affine coefficient family with
evaluation of the original homogeneous forms in one fixed physical chart. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def projectiveValueLinear {n d : ℕ} (z : Fin n → ℂ) : Form (n+1) (2*d) →ₗ[ℝ] ℂ where
  toFun G := projectiveValue G z
  map_add' F G := by simp [projectiveValue,chartNumerator,add_mul,Finset.sum_add_distrib,add_div]
  map_smul' t G := by simp [projectiveValue,chartNumerator,Complex.real_smul,←mul_div_assoc,Finset.mul_sum,mul_assoc]

def physicalCoefficientForm {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (F : Form ((3+h)+1) (2*d)) (v : Fin 12 → ℝ) :=
  F+∑ j, v j • normalizedPhysicalSlot hd p U T m g j

def SampledPlanarResidual.targetValue {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (T : ChartFrame 2) (m : ℝ)
    (G : Form ((3+h)+1) (2*d)) (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :=
  (m : ℂ)*S.exactProjectiveValue G (complexFrame T v.1,v.2)

theorem physical_coefficient_family {h d : ℕ} (hd : 4 ≤ 2*d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (T : ChartFrame 2) (m : ℝ)
    (G : Form ((3+h)+1) (2*d)) (u : Fin 12 → ℝ) (z : Fin 2 → ℂ) (w : Fin (1+h) → ℂ) :
    let slots := normalizedPhysicalSlot hd p U T m (δ*a)
    coefficientObjective (S.targetValue T m G) (fun j ↦ S.targetValue T m (slots j)) ((realSlice u,z),w) =
      S.targetValue T m (physicalCoefficientForm hd p U T m (δ*a) G u) (z,w) := by
  intro slots
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let y := realSlice p+complexFrame (E.trans U) (S.I (packFlagProduct h (complexFrame T z,w)))
  let L : Form ((3+h)+1) (2*d) →ₗ[ℝ] ℂ := projectiveValueLinear y
  change (m : ℂ)*L G + ∑ j, (u j : ℂ)*((m : ℂ)*L (slots j)) = (m : ℂ)*L (G+∑ j, u j • slots j)
  rw [map_add,map_sum,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Complex.real_smul]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
