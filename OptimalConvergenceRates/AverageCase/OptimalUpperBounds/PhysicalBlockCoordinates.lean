import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalBlockJacobian
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalCoefficientFamily

/-! The normalized twelve-dimensional physical family parametrizes one
ordinary Gaussian Taylor fiber, with an explicit block-diagonal matrix. -/

noncomputable section
open Set Finset Matrix MvPolynomial MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem normalizedPhysicalSlot_expansion {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (i : Fin 12) :
    normalizedPhysicalSlot hd p U T m g i = ∑ k, physicalBlockMatrix T m g k i • rawPhysicalSlot hd p U k := by
  apply (fullProjectiveJet p U).injective
  simp only [normalizedPhysicalSlot,rawPhysicalSlot,map_sum,map_smul,LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp only [Submodule.coe_sum,Submodule.coe_smul,pureSoftJet,smul_eq_C_mul]
  rw [normalizedSoftPolynomial_expansion,map_sum]
  simp only [map_mul,rename_C]

def binaryFiberJet {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F : Form ((3+h)+1) (2*d)) := splitBinaryJet hd (softFlagEmbedding h) (fullTaylorCoordinates p U F)

def binaryFiberForm {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (v : Fin 12 → ℝ) (y : binaryComplement hd (softFlagEmbedding h) → ℝ) : Form ((3+h)+1) (2*d) :=
  (fullTaylorCoordinates p U).symm ((splitBinaryJet hd (softFlagEmbedding h)).symm (v,y))

theorem binaryFiberJet_form {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (v : Fin 12 → ℝ) (y : binaryComplement hd (softFlagEmbedding h) → ℝ) :
    binaryFiberJet hd p U (binaryFiberForm hd p U v y) = (v,y) := by
  simp [binaryFiberJet,binaryFiberForm]

theorem binaryFiberForm_add {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (q v : Fin 12 → ℝ) (y : binaryComplement hd (softFlagEmbedding h) → ℝ) :
    binaryFiberForm hd p U (q+v) y = binaryFiberForm hd p U q y+∑ i, v i • rawPhysicalSlot hd p U i := by
  let L := fullTaylorCoordinates (d := d) p U
  let E := binaryIndexEquiv hd (softFlagEmbedding h)
  let F (a : Fin 12 → ℝ) := binaryFiberForm hd p U a y
  have H (a) : (∀ i, L (F a) (E (.inl i)) = a i) ∧ (∀ j, L (F a) (E (.inr j)) = y j) := by
    have H' := binaryFiberJet_form hd p U a y
    exact ⟨fun i ↦ congrFun (congrArg Prod.fst H') i,fun j ↦ congrFun (congrArg Prod.snd H') j⟩
  apply L.injective
  simp only [map_add,map_sum,map_smul]
  ext1 j
  obtain ⟨j,rfl⟩ := E.surjective j
  have he (i) : binaryPhysicalSlot hd (softFlagEmbedding h) i = E (.inl i) := rfl
  change L (F (q+v)) (E j) = L (F q) (E j)+(∑ i, v i • L (rawPhysicalSlot hd p U i)) (E j)
  simp only [Finset.sum_apply,Pi.smul_apply,fullTaylorCoordinates_rawPhysicalSlot,L,he]
  cases j with
  | inl i =>
    change L (F (q+v)) (E (.inl i)) = L (F q) (E (.inl i))+_
    rw [(H _).1,(H _).1]
    simp [Pi.single_apply,E.injective.eq_iff]
  | inr j =>
    change L (F (q+v)) (E (.inr j)) = L (F q) (E (.inr j))+_
    rw [(H _).2,(H _).2]
    simp [Pi.single_apply,E.injective.eq_iff]

theorem physicalCoefficientForm_fiber {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (T : ChartFrame 2) (m g : ℝ) (v q : Fin 12 → ℝ)
    (y : binaryComplement hd (softFlagEmbedding h) → ℝ) :
    physicalCoefficientForm hd p U T m g (binaryFiberForm hd p U q y) v =
      binaryFiberForm hd p U (q+(physicalBlockMatrix T m g).mulVec v) y := by
  rw [binaryFiberForm_add,physicalCoefficientForm]
  congr 1
  simp only [normalizedPhysicalSlot_expansion,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,Finset.sum_smul,mul_comm]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
