import OptimalConvergenceRates.AverageCase.Kostlan.FiniteJetLaw

/-! Conditional Gaussian box bounds after freezing all complementary ordinary coefficients. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.Kostlan

/-- Translations of the selected coefficient block may depend measurably on all
remaining coefficients. The same density and determinant bound holds on every slice. -/
theorem conditional_block_volume {n D : ℕ} (p : MonomialIndex n D → Prop) [DecidablePred p] :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : (Subtype p → ℝ) ≃ₗ[ℝ] (Subtype p → ℝ))
      (s : ({a // ¬p a} → ℝ) → (Subtype p → ℝ)), Measurable s →
      ∀ S : Set (Subtype p → ℝ), MeasurableSet S →
        law n D {G | T (fun i ↦ G i.val) + s (fun i ↦ G i.val) ∈ S} ≤
          ENNReal.ofReal C * (ENNReal.ofReal |LinearMap.det T.symm.toLinearMap| * volume S) := by
  let I := Subtype p
  let J := {a // ¬p a}
  let μ := Measure.pi (fun i : I ↦ gaussianReal 0 (variance i.val))
  let ν := Measure.pi (fun i : J ↦ gaussianReal 0 (variance i.val))
  obtain ⟨C,hC,h⟩ := pi_gaussian_le_volume (fun i : I ↦ variance i.val) (fun i ↦ variance_ne_zero i.val)
  refine ⟨C,hC,?_⟩
  intro T s hs S hS
  let A := {z : (I → ℝ) × (J → ℝ) | T z.1 + s z.2 ∈ S}
  have hA : MeasurableSet A := ((T.toContinuousLinearEquiv.continuous.measurable.comp measurable_fst).add
    (hs.comp measurable_snd)) hS
  have he := measurePreserving_piEquivPiSubtypeProd (fun a : MonomialIndex n D ↦ gaussianReal 0 (variance a)) p
  have he' : law n D {G | T (fun i ↦ G i.val) + s (fun i ↦ G i.val) ∈ S} = μ.prod ν A :=
    he.measure_preimage hA.nullMeasurableSet
  rw [he', Measure.prod_apply_symm hA]
  let B := ENNReal.ofReal C * (ENNReal.ofReal |LinearMap.det T.symm.toLinearMap| * volume S)
  calc _ ≤ ∫⁻ _y, B ∂ν := by
         apply lintegral_mono
         intro y
         let A' := T ⁻¹' ((fun z ↦ z+s y) ⁻¹' S)
         have hA' : MeasurableSet A' := T.toContinuousLinearEquiv.continuous.measurable
           ((measurable_id.add_const _) hS)
         change μ A' ≤ _
         apply (h A' hA').trans_eq
         dsimp [A',B]
         rw [Measure.addHaar_preimage_linearEquiv, measure_preimage_add_right]
       _ = _ := by simp [ν,B]

end OptimalConvergenceRates.AverageCase.Kostlan
