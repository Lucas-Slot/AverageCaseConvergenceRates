import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveJetTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardTangentAtOrigin

/-! Separating the scalar soft dilation and the invertible hard dilation
expresses the central Hessian and cubic in a fixed, real Gaussian frame. -/

noncomputable section

open Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev RealFlagBlock (h : ℕ) := (Fin 2 → ℝ) × (Fin (1+h) → ℝ)

def flagRealPacking (h : ℕ) : RealFlagBlock h ≃ₗ[ℝ] (Fin (3+h) → ℝ) :=
  (((LinearEquiv.refl ℝ (Fin 2 → ℝ)).prodCongr (hardBlockCoordinates h)).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (HardFlagAxis h) ℝ ℝ).symm).trans (reindexFlag h)

def realBlockSlice {h : ℕ} (x : RealFlagBlock h) := (realSlice x.1,realSlice x.2)

def physicalHardScale {h : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) : ChartFrame (1+h) :=
  (((hardBlockCoordinates h).trans N).trans (hardBlockCoordinates h).symm).trans
    (LinearEquiv.smulOfUnit (Units.mk0 δ hδ))

def physicalBlockScale {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) : RealFlagBlock h ≃ₗ[ℝ] RealFlagBlock h :=
  (LinearEquiv.smulOfUnit (M := Fin 2 → ℝ) (Units.mk0 (δ*a) (mul_ne_zero hδ ha))).prodCongr (physicalHardScale hδ N)

theorem physical_packed_block {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (x : RealFlagBlock h) :
    physicalRealBlockEquiv ha hδ N x=flagRealPacking h (physicalBlockScale ha hδ N x) := by
  rw [physicalRealBlockEquiv_apply,physicalBlockPoint_formula]
  apply congrArg (reindexFlag h)
  ext1 i
  cases i with
  | inl i => rfl
  | inr i => simp [physicalBlockScale,physicalHardScale,hardBlockCoordinates,LinearEquiv.smulOfUnit]

def packedFlagJet {h : ℕ} (J : MvPolynomial (Fin (3+h)) ℝ) (x : RealFlagBlock h) :=
  MvPolynomial.eval (flagRealPacking h x) J

theorem packedFlagJet_contDiff {h : ℕ} (J : MvPolynomial (Fin (3+h)) ℝ) : ContDiff ℝ ⊤ (packedFlagJet J) :=
  (real_polynomial_contDiff J).comp (flagRealPacking h).toContinuousLinearEquiv.toContinuousLinearMap.contDiff

theorem sampled_packed_jet_tensor {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) {k : ℕ} (hk : k ≠ 0) (hd : k ≤ 2*d)
    (v : Fin k → RealFlagBlock h) :
    let D := physicalBlockScale ha.ne' hδ.ne' S.N
    let g := packedFlagJet (fullProjectiveJet p U F).val
    iteratedFDeriv ℂ k S.f 0 (realBlockSlice ∘ v)=
      ((2/(δ^2*a^4)*iteratedFDeriv ℝ k g 0 (fun j ↦ D (v j)) : ℝ) : ℂ) := by
  intro D g
  let L := (flagRealPacking h).toContinuousLinearEquiv.toContinuousLinearMap
  let J₀ := (fullProjectiveJet p U F).val
  have he := L.iteratedFDeriv_comp_right (real_polynomial_contDiff J₀) 0 (i := k) (by simp)
  change iteratedFDeriv ℝ k g 0=_ at he
  rw [he,map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have H := sampled_jet_tensor S hk hd v
  simp only [physical_packed_block] at H
  exact H

theorem sampled_packed_jet_rows {h d : ℕ} (hd : 3 ≤ 2*d) {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
    {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) :
    let D := physicalBlockScale ha.ne' hδ.ne' S.N
    let g := packedFlagJet (fullProjectiveJet p U F).val
    let m := 2/(δ^2*a^4)
    (∀ x y : RealFlagBlock h, fderiv ℂ (fderiv ℂ S.f) 0 (realBlockSlice x) (realBlockSlice y)=
      ((m*fderiv ℝ (fderiv ℝ g) 0 (D x) (D y) : ℝ) : ℂ)) ∧
    (∀ x y z : RealFlagBlock h, fderiv ℂ (fderiv ℂ (fderiv ℂ S.f)) 0 (realBlockSlice x) (realBlockSlice y) (realBlockSlice z)=
      ((m*fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 (D x) (D y) (D z) : ℝ) : ℂ)) := by
  intro D g m
  constructor
  · intro x y
    have H := sampled_packed_jet_tensor S (by decide : 2 ≠ 0) (by omega) ![x,y]
    simp only [iteratedFDeriv_two_apply] at H
    exact H
  · intro x y z
    have H := sampled_packed_jet_tensor S (by decide : 3 ≠ 0) hd ![x,y,z]
    simp only [iteratedFDeriv_succ_apply_right (n := 2),iteratedFDeriv_two_apply] at H
    exact H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
