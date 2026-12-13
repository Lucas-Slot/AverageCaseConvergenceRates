import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetResponses
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlotUnit

/-! The twelve physical projective Taylor directions for a fixed outer
linear chart and amplitude. Evaluation in the target variables recovers
each prescribed binary monomial exactly before the rational unit. -/

noncomputable section
open Set Metric Complex MvPolynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryJetDegree (j : Fin 12) := (binaryJetPowers j).1+(binaryJetPowers j).2

theorem binaryJetDegree_le (j : Fin 12) : 2 ≤ binaryJetDegree j ∧ binaryJetDegree j ≤ 4 := by
  have H := j.isLt
  unfold binaryJetDegree binaryJetPowers
  split_ifs <;> simp only [Prod.fst,Prod.snd] <;> omega

theorem complexFrame_symm_apply {n : ℕ} (T : ChartFrame n) (z : Fin n → ℂ) :
    complexFrame T.symm (complexFrame T z) = z := by
  rw [←complexFrame_trans_apply,LinearEquiv.self_trans_symm]
  ext1 i
  simp [complexFrame_apply,Pi.single_apply,apply_ite,ite_mul]

def normalizedSoftPolynomial (T : ChartFrame 2) (m g : ℝ) (j : Fin 12) : MvPolynomial (Fin 2) ℝ :=
  C (m*g^(binaryJetDegree j))⁻¹ *
    ((tiltLinearForm T.symm 0)^(binaryJetPowers j).1 * (tiltLinearForm T.symm 1)^(binaryJetPowers j).2)

theorem normalizedSoftPolynomial_homogeneous (T : ChartFrame 2) (m g : ℝ) (j : Fin 12) :
    (normalizedSoftPolynomial T m g j).IsHomogeneous (binaryJetDegree j) := by
  have hlin (i : Fin 2) : (tiltLinearForm T.symm i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ ↦ isHomogeneous_C_mul_X ..)
  apply IsHomogeneous.C_mul
  simpa only [binaryJetDegree,one_mul] using ((hlin 0).pow (binaryJetPowers j).1).mul ((hlin 1).pow (binaryJetPowers j).2)

theorem normalizedSoftPolynomial_value (T : ChartFrame 2) {m g : ℝ} (hm : m ≠ 0) (hg : g ≠ 0)
    (j : Fin 12) (z : Fin 2 → ℂ) :
    (m : ℂ)*(g : ℂ)^(binaryJetDegree j)*evalComplex (complexFrame T z) (normalizedSoftPolynomial T m g j) =
      binaryComplexMonomial j z := by
  have he (i : Fin 2) : evalComplex (complexFrame T z) (tiltLinearForm T.symm i) = z i := by
    have H := congrFun (complexFrame_symm_apply T z) i
    simpa [evalComplex,tiltLinearForm,complexFrame_apply] using H
  simp only [normalizedSoftPolynomial,map_mul,map_pow,he]
  rw [show evalComplex (complexFrame T z) (C (m*g^(binaryJetDegree j))⁻¹) = (((m*g^(binaryJetDegree j))⁻¹ : ℝ) : ℂ) by simp [evalComplex]]
  push_cast
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  unfold binaryComplexMonomial
  field_simp [hm',hg']

def normalizedPhysicalSlot {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (j : Fin 12) :
    Form ((3+h)+1) (2*d) :=
  (fullProjectiveJet p U).symm (pureSoftJet ((binaryJetDegree_le j).2.trans hd)
    (normalizedSoftPolynomial T m g j) (normalizedSoftPolynomial_homogeneous T m g j))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
