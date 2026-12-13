import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalRealTensors
import OptimalConvergenceRates.AverageCase.Kostlan.OrderedTaylorComponents
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! All real derivative tensors of the projective objective through the
form degree agree with those of the ordinary full Taylor polynomial. -/

noncomputable section

open MvPolynomial
open OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_polynomial_contDiff {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin n → ℝ ↦ a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)

theorem projective_full_jet_tensors {n d k : ℕ} (hk : k ≤ 2*d) (p : Fin n → ℝ)
    (U : ChartFrame n) (F : Form (n+1) (2*d)) :
    iteratedFDeriv ℝ k (fun y ↦ affineProjectiveValue F (p+U y)) 0=
      iteratedFDeriv ℝ k (fun y ↦ eval y (fullProjectiveJet p U F).val) 0 := by
  let J := (fullProjectiveJet p U F).val
  let f (y : Fin n → ℝ) := affineProjectiveValue F (p+U y)
  have hf : ContDiff ℝ ⊤ f := (contDiff_affineProjectiveValue F).comp
    (contDiff_const.add U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun ℝ (Fin n))
  intro i
  simp only [Pi.basisFun_apply]
  change iteratedFDeriv ℝ k f 0 (fun j ↦ Pi.single (i j) 1)=
    iteratedFDeriv ℝ k (fun y ↦ eval y J) 0 (fun j ↦ Pi.single (i j) 1)
  let l := (List.ofFn i).reverse
  have hl : l.length ≤ 2*d := by simpa [l] using hk
  have he := mixedPartial_rational l J 1 (by simp) (J : MvPowerSeries _ ℝ) (by simp)
  simp only [map_one,div_one,←MvPowerSeries.coeff_zero_eq_constantCoeff_apply,seriesPartial_coeff,
    zero_add,MvPolynomial.coeff_coe] at he
  rw [←tensor_coordinate_partial hf,←tensor_coordinate_partial (real_polynomial_contDiff J)]
  change mixedPartial l f 0=mixedPartial l (fun y ↦ eval y J) 0
  rw [he,show mixedPartial l f 0=_ from projectiveTaylorBlock_mixedPartial le_rfl F p U l hl,
    ←fullProjectiveJet_coordinates]
  congr 1
  change J.coeff (tangentExponent (partialJetIndex le_rfl l hl).val)=J.coeff (partialExponent l)
  rw [partialJetIndex_exponent]

theorem sampled_jet_tensor {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {k : ℕ} (hk : k ≠ 0) (hd : k ≤ 2*d) (v : Fin k → (Fin 2 → ℝ) × (Fin (1+h) → ℝ)) :
    iteratedFDeriv ℂ k S.f 0 (fun j ↦ (realSlice (v j).1,realSlice (v j).2))=
      ((2/(δ^2*a^4)*iteratedFDeriv ℝ k (fun y ↦ eval y (fullProjectiveJet p U F).val) 0
        (fun j ↦ physicalRealBlockEquiv ha.ne' hδ.ne' S.N (v j)) : ℝ) : ℂ) := by
  rw [sampled_real_tensor S hk v,projective_full_jet_tensors hd]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
