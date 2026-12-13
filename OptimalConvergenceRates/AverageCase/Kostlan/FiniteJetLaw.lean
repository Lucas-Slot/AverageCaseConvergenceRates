import OptimalConvergenceRates.AverageCase.Kostlan.CoefficientDensity
import OptimalConvergenceRates.AverageCase.Kostlan.PoleJetCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Gaussian volume bounds for finite blocks of ordinary monomial and pole-jet coordinates. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.Kostlan

/-- Uniform density bound for a finite independent Gaussian coordinate block,
including blocks with no coordinates. -/
theorem pi_gaussian_le_volume {I : Type*} [Fintype I] (v : I → NNReal) (hv : ∀ i, v i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set (I → ℝ), MeasurableSet S →
      (Measure.pi (fun i ↦ gaussianReal 0 (v i))) S ≤ ENNReal.ofReal C * volume S := by
  let c (i : I) := (Real.sqrt (2*Real.pi*(v i:ℝ)))⁻¹
  have hc (i : I) : 0 < c i := by
    have := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
    dsimp [c]; positivity
  refine ⟨∏ i, c i,prod_pos (fun i _ ↦ hc i),?_⟩
  intro S hs
  rw [pi_gaussianReal_eq_withDensity v hv, withDensity_apply _ hs, ← setLIntegral_const]
  apply setLIntegral_mono' hs
  intro z _
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, prod_mul_distrib, ← Real.exp_sum]
  apply mul_le_of_le_one_right (prod_nonneg (fun i _ ↦ (hc i).le))
  apply Real.exp_le_one_iff.mpr
  exact sum_nonpos fun i _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Restricting the ordinary Kostlan form to any monomial block selects its corresponding
independent Gaussian product law. -/
theorem measurePreserving_block {n D : ℕ} (p : MonomialIndex n D → Prop) [DecidablePred p] :
    MeasurePreserving (fun G : Form n D ↦ fun i : Subtype p ↦ G i.val) (law n D)
      (Measure.pi fun i : Subtype p ↦ gaussianReal 0 (variance i.val)) := by
  exact measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
    (fun i : MonomialIndex n D ↦ gaussianReal 0 (variance i)) p)

/-- Homogeneous coefficient indexed by a tangent multi-index, balanced by the last
coordinate to keep the total homogeneous degree fixed. -/
def poleTaylorIndex {n D : ℕ} (u : Fin n → ℕ) (hu : ∑ i, u i ≤ D) : MonomialIndex (n+1) D :=
  ⟨Fin.lastCases ⟨D-∑ i, u i, by omega⟩ (fun i ↦ ⟨u i, Nat.lt_succ_of_le
    ((single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hu)⟩), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
    omega⟩

@[simp] theorem poleTaylorIndex_castSucc {n D : ℕ} (u : Fin n → ℕ) (hu : ∑ i, u i ≤ D) (i : Fin n) :
    ((poleTaylorIndex u hu).val i.castSucc).val = u i := by simp [poleTaylorIndex]

/-- The selected coordinates are precisely all coefficients through tangent degree `q`
in the dehomogenized chart at the pole. -/
def PoleJetIndex (n D q : ℕ) := {a : MonomialIndex (n+1) D // ∑ i : Fin n, (a.val i.castSucc).val ≤ q}
deriving Fintype

def poleJetBlock (n D q : ℕ) (G : Form (n+1) D) (a : PoleJetIndex n D q) : ℝ := G a.val

theorem poleJetBlock_surjective (n D q : ℕ) : Function.Surjective (poleJetBlock n D q) := by
  classical
  intro z
  refine ⟨fun a ↦ if h : ∑ i : Fin n, (a.val i.castSucc).val ≤ q then z ⟨a,h⟩ else 0,?_⟩
  funext a
  exact dif_pos a.property

/-- The joint pole coefficient jets have a uniform density bound, also after
translation and an invertible linear change in the jet coordinates. -/
theorem poleJet_volume_upper (n D q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : (PoleJetIndex n D q → ℝ) ≃ₗ[ℝ] (PoleJetIndex n D q → ℝ))
      (s : PoleJetIndex n D q → ℝ) (S : Set (PoleJetIndex n D q → ℝ)), MeasurableSet S →
      law (n+1) D {G | T (poleJetBlock n D q G) + s ∈ S} ≤
        ENNReal.ofReal C * (ENNReal.ofReal |LinearMap.det T.symm.toLinearMap| * volume S) := by
  classical
  let I := PoleJetIndex n D q
  obtain ⟨C,hC,hbound⟩ := pi_gaussian_le_volume (fun i : I ↦ variance i.val) (fun i ↦ variance_ne_zero i.val)
  refine ⟨C,hC,?_⟩
  intro T s S hS
  have hm := measurePreserving_block (fun a : MonomialIndex (n+1) D ↦ ∑ i : Fin n, (a.val i.castSucc).val ≤ q)
  let A := T ⁻¹' ((fun z ↦ z+s) ⁻¹' S)
  have hA : MeasurableSet A := T.toContinuousLinearEquiv.continuous.measurable ((measurable_id.add_const s) hS)
  change law (n+1) D (poleJetBlock n D q ⁻¹' A) ≤ _
  apply (hm.measure_preimage hA.nullMeasurableSet).le.trans
  apply (hbound A hA).trans_eq
  dsimp only [A]
  rw [Measure.addHaar_preimage_linearEquiv, measure_preimage_add_right]

end OptimalConvergenceRates.AverageCase.Kostlan
