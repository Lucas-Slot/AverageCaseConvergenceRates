import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowthCertificate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! A Borel test for failed quadratic growth from evaluations of an observed
objective. It agrees with the geometric test on every continuous realization. -/

noncomputable section

open Set Metric MeasureTheory
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem measurable_growth_failure_test {Ω : Type*} [MeasurableSpace Ω] {K : Set TiltPlane}
    (hK : IsCompact K) (κ : ℝ) (obs : Ω → TiltPlane → ℝ)
    (hobs : ∀ y ∈ K, Measurable fun ω ↦ obs ω y) :
    ∃ E : Set Ω, MeasurableSet E ∧
      ∀ (ω : Ω) (P : TiltPlane → ℝ), ContinuousOn P K → EqOn (obs ω) P K →
        (ω ∈ E ↔ ¬HasQuadraticGrowth P K κ 0) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let good := {f : C(K,ℝ) | ∃ x : K, ∀ y : K, κ*‖y.val-x.val‖^2 ≤ f y-f x}
  let pairs := ⋂ y : K, {p : C(K,ℝ) × K |
    κ*‖y.val-p.2.val‖^2 ≤ p.1 y-p.1 p.2}
  have hpairs : IsClosed pairs := by
    apply isClosed_iInter
    intro y
    apply isClosed_le
    · fun_prop
    · exact ((continuous_eval_const y).comp continuous_fst).sub continuous_eval
  have hclosed : IsClosed good := by
    convert isClosedMap_fst_of_compactSpace pairs hpairs using 1
    ext f
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(f,x),mem_iInter.mpr hx,rfl⟩
    · rintro ⟨⟨f,x⟩,hx,rfl⟩
      exact ⟨x,mem_iInter.mp hx⟩
  let i := MeasurableEquiv.continuousMapToFun K ℝ
  have hsub := i.symm.measurable hclosed.measurableSet.compl
  obtain ⟨S,hS,hpre⟩ := hsub
  let obs' (ω : Ω) (y : K) := obs ω y
  have hm : Measurable obs' := .of_eval fun (y : K) ↦ hobs y.val y.property
  refine ⟨obs' ⁻¹' S,hm hS,?_⟩
  intro ω P hP he
  let G : C(K,ℝ) := ⟨fun y ↦ P y,hP.restrict⟩
  have hvalues : obs' ω = (i G).val := funext fun y ↦ he y.property
  have hs : (i G).val ∈ S ↔ G ∉ good := by
    change i G ∈ Subtype.val ⁻¹' S ↔ _
    rw [hpre]
    simp
  rw [mem_preimage,hvalues,hs]
  apply not_congr
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,x.property,?_⟩
    intro y hy
    have hh : κ*‖y-x.val‖^2 ≤ P y-P x := hx ⟨y,hy⟩
    simpa [tiltedObjective] using hh
  · rintro ⟨x,hx,hm⟩
    refine ⟨⟨x,hx⟩,?_⟩
    intro y
    change κ*‖y.val-x‖^2 ≤ P y-P x
    simpa [tiltedObjective] using hm y y.property

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
