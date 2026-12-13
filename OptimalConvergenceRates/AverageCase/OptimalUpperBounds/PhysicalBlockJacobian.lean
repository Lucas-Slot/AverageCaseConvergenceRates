import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinarySubstitution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryPhysicalCoordinates

/-! The three diagonal blocks of the outer normalization in the ordinary
projective Taylor coordinates. The determinant accounts for all twelve
physical quadratic, cubic and quartic coefficients. -/

noncomputable section
open Finset Matrix MvPolynomial MeasureTheory
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryBlockEquiv : (Fin 3 ⊕ Fin 4 ⊕ Fin 5) ≃ Fin 12 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def quadraticSlot (i : Fin 3) := binaryBlockEquiv (.inl i)
def cubicSlot (i : Fin 4) := binaryBlockEquiv (.inr (.inl i))
def quarticSlot (i : Fin 5) := binaryBlockEquiv (.inr (.inr i))

theorem quadraticSlot_powers (i : Fin 3) : binaryJetPowers (quadraticSlot i) = (i.rev.val,i.val) := by
  fin_cases i <;> decide
theorem cubicSlot_powers (i : Fin 4) : binaryJetPowers (cubicSlot i) = (i.rev.val,i.val) := by
  fin_cases i <;> decide
theorem quarticSlot_powers (i : Fin 5) : binaryJetPowers (quarticSlot i) = (i.rev.val,i.val) := by
  fin_cases i <;> decide

def normalizedBinaryBlock (j : ℕ) (T : ChartFrame 2) (m g : ℝ) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  (m*g^j)⁻¹ • frameBinaryChange j T.symm

def physicalBlockMatrix (T : ChartFrame 2) (m g : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.reindex binaryBlockEquiv binaryBlockEquiv (Matrix.fromBlocks (normalizedBinaryBlock 2 T m g) 0 0
    (Matrix.fromBlocks (normalizedBinaryBlock 3 T m g) 0 0 (normalizedBinaryBlock 4 T m g)))

theorem frameBinaryChange_det (j : ℕ) (T : ChartFrame 2) :
    (frameBinaryChange j T).det = (LinearMap.det T.toLinearMap)^((j+1)*j/2) := by
  rw [frameBinaryChange,binaryFormChange_det,←LinearMap.det_toMatrix',Matrix.det_fin_two]
  rfl

theorem normalizedBinaryBlock_det (j : ℕ) (T : ChartFrame 2) (m g : ℝ) :
    (normalizedBinaryBlock j T m g).det = (m*g^j)⁻¹^(j+1)*(LinearMap.det T.symm.toLinearMap)^((j+1)*j/2) := by
  rw [normalizedBinaryBlock,Matrix.det_smul,frameBinaryChange_det,Fintype.card_fin]

theorem physicalBlockMatrix_det (T : ChartFrame 2) (m g : ℝ) :
    (physicalBlockMatrix T m g).det = (m⁻¹)^12*(g⁻¹)^38*(LinearMap.det T.symm.toLinearMap)^19 := by
  rw [physicalBlockMatrix,Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁]
  simp only [normalizedBinaryBlock_det,_root_.mul_inv_rev,←inv_pow]
  norm_num
  <;> ring

theorem physicalBlockMatrix_det_ne_zero (T : ChartFrame 2) {m g : ℝ} (hm : m ≠ 0) (hg : g ≠ 0) :
    (physicalBlockMatrix T m g).det ≠ 0 := by
  rw [physicalBlockMatrix_det]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hm)) (pow_ne_zero _ (inv_ne_zero hg)))
    (pow_ne_zero _ T.symm.isUnit_det'.ne_zero)

theorem normalizedSoftPolynomial_block (j : ℕ) (e : Fin (j+1) → Fin 12)
    (he : ∀ i, binaryJetPowers (e i) = (i.rev.val,i.val)) (T : ChartFrame 2) (m g : ℝ) (i : Fin (j+1)) :
    normalizedSoftPolynomial T m g (e i) =
      ∑ k, C (normalizedBinaryBlock j T m g k i)*rawBinaryPolynomial (e k) := by
  have hj : binaryJetDegree (e i) = j := by simp [binaryJetDegree,he,Fin.val_rev]; omega
  simp only [normalizedSoftPolynomial,hj,he,Prod.fst,Prod.snd]
  rw [frameBinaryChange_polynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [normalizedBinaryBlock,Matrix.smul_apply,smul_eq_mul,map_mul,rawBinaryPolynomial,he,binaryBasisPolynomial]
  ring

theorem normalizedSoftPolynomial_expansion (T : ChartFrame 2) (m g : ℝ) (i : Fin 12) :
    normalizedSoftPolynomial T m g i = ∑ k, C (physicalBlockMatrix T m g k i)*rawBinaryPolynomial k := by
  obtain ⟨i,rfl⟩ := binaryBlockEquiv.surjective i
  rw [←binaryBlockEquiv.sum_comp]
  simp only [Fintype.sum_sum_type,physicalBlockMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases i with i | i | i
  · simpa [Matrix.fromBlocks,quadraticSlot] using
      normalizedSoftPolynomial_block 2 quadraticSlot quadraticSlot_powers T m g i
  · simpa [Matrix.fromBlocks,cubicSlot] using
      normalizedSoftPolynomial_block 3 cubicSlot cubicSlot_powers T m g i
  · simpa [Matrix.fromBlocks,quarticSlot] using
      normalizedSoftPolynomial_block 4 quarticSlot quarticSlot_powers T m g i

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
