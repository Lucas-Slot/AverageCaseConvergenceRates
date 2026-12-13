import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalObservationJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedProfile

/-! Coordinates for both the forward hard matrix and its inverse. The value used in
the tests only involves the forward matrix. -/

noncomputable section

open Set Metric Matrix
open OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev ObservationHardMatrix (h : ℕ) := Matrix (HardFlagAxis h) (HardFlagAxis h) ℝ

def observationMatrixOf {ι : Type*} [Fintype ι] [DecidableEq ι] (N : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    Matrix ι ι ℝ := fun i j ↦ N (Pi.single j 1) i

theorem observationMatrixOf_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (v : ι → ℝ) : (observationMatrixOf N).mulVec v = N v := by
  have he : (∑ j, v j • (Pi.single j (1 : ℝ) : ι → ℝ)) = v := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply, smul_eq_mul, mul_ite]
  ext i
  conv_rhs => rw [← he, map_sum]
  simp [observationMatrixOf, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

def hardFrameOfObservationMatrices {h : ℕ} (N I : ObservationHardMatrix h)
    (hl : ∀ x, I.mulVec (N.mulVec x) = x) (hr : ∀ x, N.mulVec (I.mulVec x) = x) :
    ObservationHardFrame h where
  toFun := N.mulVec
  invFun := I.mulVec
  left_inv := hl
  right_inv := hr
  map_add' := Matrix.mulVec_add _
  map_smul' t v := Matrix.mulVec_smul _ _ _

def observationBlockColumn {h : ℕ} (a δ : ℝ) (N : ObservationHardMatrix h) (j : Fin (3 + h)) :=
  let v := (reindexFlag h).symm (Pi.single j (1 : ℝ))
  reindexFlag h (Sum.elim (fun i ↦ δ * a * v (.inl i))
    (fun i ↦ δ * N.mulVec (fun k ↦ v (.inr k)) i))

def observationFrameMatrix {h : ℕ} (U : Matrix (Fin (3 + h)) (Fin (3 + h)) ℝ)
    (a δ : ℝ) (N : ObservationHardMatrix h) : ObservationMatrix (3 + h) :=
  fun i j ↦ U.mulVec (observationBlockColumn a δ N j) i

theorem observationFrameMatrix_eq {h : ℕ} (U : ChartFrame (3 + h)) {a δ : ℝ}
    (ha : a ≠ 0) (hδ : δ ≠ 0) (N : ObservationHardFrame h) (A : ObservationHardMatrix h)
    (hA : ∀ x, A.mulVec x = N x) :
    observationFrameMatrix (observationMatrixOf U) a δ A =
      observationMatrixOf (physicalObservationFrame U ha hδ N) := by
  funext i j
  unfold observationFrameMatrix
  rw [observationMatrixOf_mulVec]
  apply congrArg (fun w ↦ U w i)
  apply (reindexFlag h).symm.injective
  change (reindexFlag h).symm ((reindexFlag h) _) =
    (reindexFlag h).symm ((reindexFlag h) (sampledBlockFrame a δ ha hδ N _))
  simp only [LinearEquiv.symm_apply_apply]
  funext k
  cases k with
  | inl k => rfl
  | inr k => exact congrArg (fun z ↦ δ * z k) (hA _)

theorem observationFrameMatrix_continuous {X : Type*} [TopologicalSpace X] {h : ℕ} {a : X → ℝ}
    {U : X → ObservationMatrix (3 + h)} {N : X → ObservationHardMatrix h}
    (ha : Continuous a) (hU : Continuous U) (hN : Continuous N) (δ : ℝ) :
    Continuous (fun x ↦ observationFrameMatrix (U x) (a x) δ (N x)) := by
  have hc (j : Fin (3 + h)) : Continuous (fun x ↦ observationBlockColumn (a x) δ (N x) j) := by
    apply (reindexFlag h).toContinuousLinearEquiv.continuous.comp
    apply continuous_pi
    intro k
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct] <;> fun_prop
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold observationFrameMatrix Matrix.mulVec dotProduct
  fun_prop

def realObservationData {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d)) (p : Fin (3 + h) → ℝ)
    (A : ObservationMatrix (3 + h)) (m : ℝ) : ComplexObservationData h d :=
  (fun i ↦ (F i : ℂ), realSlice p, (fun i j ↦ (A i j : ℂ)), (m : ℂ),
    ((spherePolyMin F.toMvPolynomial : ℝ) : ℂ))

theorem realObservationData_continuous {X : Type*} [TopologicalSpace X] {h d : ℕ}
    {F : X → Form ((3 + h) + 1) (2 * d)} {p : X → Fin (3 + h) → ℝ}
    {A : X → ObservationMatrix (3 + h)} {m : X → ℝ} (hF : Continuous F)
    (hp : Continuous p) (hA : Continuous A) (hm : Continuous m) :
    Continuous fun x ↦ realObservationData (F x) (p x) (A x) (m x) := by
  have hmin := (continuous_sample_min (D := 2 * d) (show 0 < (3 + h) + 1 by omega)).comp hF
  unfold realObservationData realSlice
  fun_prop

theorem observationDataValue_eq {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : ObservationHardFrame h) :
    let b := realObservationData F p (observationMatrixOf (physicalObservationFrame U ha hδ N))
      (2 / (δ ^ 2 * a ^ 4))
    observationDataPoint b = physicalObservationPoint p U ha hδ N ∧
      observationDataValue b = physicalObservationObjective F p U ha hδ N := by
  intro b
  have h (z : ObservationBlock h) : observationDataPoint b z = physicalObservationPoint p U ha hδ N z := by
    funext i
    rw [physicalObservationPoint, Pi.add_apply, complexFrame_apply]
    rfl
  exact ⟨funext h, funext fun z ↦ by
    unfold observationDataValue observationDataDenominator observationDataNumerator
    simp only [h]
    rfl⟩

theorem realObservationData_denominator {h d : ℕ} (F : Form ((3 + h) + 1) (2 * d))
    (p : Fin (3 + h) → ℝ) (A : ObservationMatrix (3 + h)) (m : ℝ) (v : Fin 2 → ℝ) :
    observationDataDenominator (realObservationData F p A m) (realSlice v, 0) ≠ 0 := by
  have hz : realSlice (0 : Fin (1 + h) → ℝ) = 0 := by ext i; simp [realSlice]
  have hreal (j : Fin (3 + h)) : (packFlagProduct h (realSlice v, 0) j).im = 0 := by
    rw [← hz, packFlagProduct_real]
    simp [realSlice]
  apply norm_pos_iff.mp
  apply (by norm_num : (0 : ℝ) < 1 / 2).trans_le
  apply chartDenominator_norm_lower
  simp [observationDataPoint, realObservationData, realSlice, Complex.add_im,
    Complex.im_sum, Complex.mul_im, hreal]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
