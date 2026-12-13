import OptimalConvergenceRates.AverageCase.UpperBounds.SparsePatchVector
import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientDerivativeConstructionReduction

/-!
# Unconditional ambient factor construction

This file combines the quantitative good-event patch system with its factor-count-free
vector derivative estimate.  It discharges the last deterministic construction hypothesis
used by the exponent-five expectation theorem.
-/

open Finset Set MvPolynomial MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The exact finite patch factors give the required natural-scale ambient construction in
every successor dimension of sphere dimension at least two. -/
theorem hasProjectedFactorNaturalScaleAmbientDerivativeConstruction_succ
    {d D : ℕ} (hd : 2 ≤ d) :
    HasProjectedFactorNaturalScaleAmbientDerivativeConstruction (d + 1) D := by
  obtain ⟨a, beta0, Aext, Alocal, ha, hbeta0, hAext, hAlocal, hscalar⟩ :=
    exists_uniform_goodEvent_scalarFactorJets (D := D) hd 24
  let A : ℝ := ((d : ℝ) + 2) * max Aext Alocal
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, 1, hA, by norm_num, by norm_num, ?_⟩
  intro G t hunit hnotSmall ht htupper
  have ht1 : t ≤ 1 := htupper.le
  have hgood : GoodAtScale G t := ⟨hunit, hnotSmall⟩
  have hfinite := hgood.sphereLocalMinimizerSet_finite (by omega) hunit ht
  letI : Fintype (SphereLocalMinimum G) := hfinite.fintype
  obtain ⟨hsep, hdisjoint, hlocalExact, hgap, hext, hbase, hlocal⟩ :=
    hscalar G t inferInstance hunit hgood ht ht1
  let I := FinitePatchFactorIndex (SphereLocalMinimum G) d
  let N := Fintype.card I
  let e : I ≃ Fin N := Fintype.equivFin I
  let family : I → (Fin (d + 1) → ℝ) → ℝ :=
    radialFinitePatchFactor G a beta0 t
  let familyFin : Fin N → (Fin (d + 1) → ℝ) → ℝ :=
    fun i ↦ family (e.symm i)
  have hsmooth (i : Fin N) : ContDiff ℝ 24 (familyFin i) := by
    dsimp [familyFin, family, e, I, N, radialFinitePatchFactor]
    exact goodEvent_radialFinitePatchFactor_contDiff G hbeta0 ht _
  let g : Fin N → C(sphereSet (d + 1), ℝ) := fun i ↦
    { toFun := fun x ↦ familyFin i x.1
      continuous_toFun := (hsmooth i).continuous.comp continuous_subtype_val }
  let gAmbientVector : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin N) :=
    finiteEuclideanVector (fun i x ↦ familyFin i x)
  refine ⟨N, g, gAmbientVector, ?_, ?_, ?_⟩
  · intro x
    have hexact := goodEvent_radialFinitePatchFactor_exact G ha hbeta0 ht
      hdisjoint hlocalExact hgap x.1 x.2
    change centeredFormEvaluation G x.1 = ∑ i, (g i x) ^ 2
    calc
      centeredFormEvaluation G x.1 = ∑ s : I, family s x.1 ^ 2 := by
        simpa [I, family, radialFinitePatchFactor] using hexact.symm
      _ = ∑ i : Fin N, family (e.symm i) x.1 ^ 2 := by
        exact (e.symm.sum_comp (fun s ↦ family s x.1 ^ 2)).symm
      _ = ∑ i, (g i x) ^ 2 := by rfl
  · intro i x
    rfl
  · refine ⟨contDiff_finiteEuclideanVector familyFin hsmooth, hA.le, ht, ht1, ?_⟩
    intro j hj x
    simpa [gAmbientVector, familyFin, family, e, I, N, A] using
      (radialFinitePatchVector_naturalScale_sq G ha hbeta0 ht hsep hext hbase hlocal
        hAext.le hAlocal.le x.1 x.2 j hj)

/-- In every ambient dimension at least three, the projected factors required by the
exponent-five proof exist with uniform natural-scale ambient derivative bounds. -/
theorem hasProjectedFactorNaturalScaleAmbientDerivativeConstruction
    {n D : ℕ} (hn : 3 ≤ n) :
    HasProjectedFactorNaturalScaleAmbientDerivativeConstruction n D := by
  let d := n - 1
  have hd : 2 ≤ d := by omega
  have hnd : n = d + 1 := by omega
  rw [hnd]
  exact hasProjectedFactorNaturalScaleAmbientDerivativeConstruction_succ hd

end OptimalConvergenceRates.AverageCase.UpperBounds
