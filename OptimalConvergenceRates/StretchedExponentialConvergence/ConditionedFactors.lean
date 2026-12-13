import OptimalConvergenceRates.StretchedExponentialConvergence.PeriodicLocalFactors
import OptimalConvergenceRates.StretchedExponentialConvergence.GlobalPartition
import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyConvergence
import OptimalConvergenceRates.StretchedExponentialConvergence.UniformParameters
import OptimalConvergenceRates.StretchedExponentialConvergence.ConditionedTaylor

/-!
# Uniform finite factors for conditioned cosine lifts

The local periodic factors and the exterior factor form a finite exact sum of squares.
Their real derivative estimates give the complex torus estimates used by Fourier truncation.
-/

noncomputable section

open Finset Matrix
open scoped ContDiff Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

variable {n : ℕ}

/-- Regard a continuous real torus function as a complex continuous map. -/
def complexifyTorusFunction (f : UnitAddTorus (Fin n) → ℝ) (hf : Continuous f) :
    C(UnitAddTorus (Fin n), ℂ) :=
  ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp hf⟩

@[simp] theorem complexifyTorusFunction_apply (f : UnitAddTorus (Fin n) → ℝ)
    (hf : Continuous f) (y : UnitAddTorus (Fin n)) :
    complexifyTorusFunction f hf y = (f y : ℂ) := rfl

theorem hasTorusGevreyBound_complexifyTorusFunction
    {f : UnitAddTorus (Fin n) → ℝ} (hf : Continuous f) {η C B : ℝ}
    (hsmooth : ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))))
    (hbound : ∀ y j t, HasGevreyDerivBoundAt
      (fun u ↦ f (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η C B) :
    HasTorusGevreyBound (complexifyTorusFunction f hf) η C B := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hsmooth, fun k j y t ↦ ?_⟩
  change ‖iteratedDeriv k (fun u ↦
    (f (fun i ↦ (Function.update y j u i : UnitAddCircle)) : ℂ)) t‖ ≤ _
  have heq := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hbound y j t).smooth
    (i := k) (by simp)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Function.comp_def,
    Complex.ofRealLI_apply, Real.norm_eq_abs] at heq
  rw [heq]
  exact (hbound y j t).bound k

/-- Reindex any finite family of real squares by `Fin`, with no loss in its budgets. -/
theorem exists_fin_complex_factors_of_real_factors {ι : Type*} [Fintype ι]
    (f : ι → UnitAddTorus (Fin n) → ℝ) (h : UnitAddTorus (Fin n) → ℝ)
    {η C B K : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ K)
    (hcontinuous : ∀ a, Continuous (f a))
    (hsmooth : ∀ a, ContDiff ℝ ∞
      (fun y : Fin n → ℝ ↦ f a (fun i ↦ (y i : UnitAddCircle))))
    (hbound : ∀ a y j t, HasGevreyDerivBoundAt
      (fun u ↦ f a (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η C B)
    (hidentity : ∀ y, h y = ∑ a, f a y ^ 2) :
    ∃ N : ℕ, ∃ g : Fin N → C(UnitAddTorus (Fin n), ℂ),
      (N : ℝ) ≤ K ∧ (∀ a, HasTorusGevreyBound (g a) η C B) ∧
      ∀ y, h y = ∑ a, ‖g a y‖ ^ 2 := by
  classical
  let e := Fintype.equivFin ι
  let g (a : Fin (Fintype.card ι)) :=
    complexifyTorusFunction (f (e.symm a)) (hcontinuous (e.symm a))
  refine ⟨Fintype.card ι, g, hcard, ?_, ?_⟩
  · intro a
    exact hasTorusGevreyBound_complexifyTorusFunction _ (hsmooth _) (hbound _)
  · intro y
    rw [hidentity]
    calc
      ∑ a, f a y ^ 2 = ∑ a : Fin (Fintype.card ι), f (e.symm a) y ^ 2 :=
        (e.symm.sum_comp (fun a ↦ f a y ^ 2)).symm
      _ = ∑ a, ‖g a y‖ ^ 2 := by
        simp only [g, complexifyTorusFunction_apply, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]

/-- One row per minimizer and coordinate, together with one exterior factor. -/
abbrev ConditionedFactorIndex (Z : Finset (UnitAddTorus (Fin n))) := Option (Z × Fin n)

theorem conditionedFactorIndex_card_le {α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hd : (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint (fun z ↦ Metric.ball z α)) :
    (Fintype.card (ConditionedFactorIndex Z) : ℝ) ≤ conditionedFactorCount n α := by
  have hden : 0 < (2 * α) ^ n := pow_pos (by positivity) _
  have hcard : (Z.card : ℝ) ≤ 1 / (2 * α) ^ n :=
    (le_div_iff₀ hden).mpr (torus_disjoint_balls_card_mul_le_one Z hα hαhalf hd)
  simp only [ConditionedFactorIndex, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    conditionedFactorCount]
  calc
    (Z.card : ℝ) * n + 1 ≤ (1 / (2 * α) ^ n) * n + 1 :=
      add_le_add (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg n)) le_rfl
    _ = _ := by ring

/-- Conditioning produces actual finite smooth square roots with parameter-only budgets. -/
theorem CubeLiftConditioned.exists_gevrey_factors
    {p : MvPolynomial (Fin n) ℝ} {α β lam : ℝ}
    (hcond : CubeLiftConditioned p α β lam) (_hn : 1 ≤ n) {η U : ℝ} {D : ℕ}
    (hη : 0 < η) (hU : 0 < U) (hD : p.totalDegree ≤ D)
    (hbudget : centeredCubeFourierNorm p ≤ U) :
    ∃ N : ℕ, ∃ g : Fin N → C(UnitAddTorus (Fin n), ℂ),
      (N : ℝ) ≤ conditionedFactorCount n α ∧
      (∀ a, HasTorusGevreyBound (g a) η (conditionedFactorAmplitude n D U α β lam η)
        (conditionedFactorBase n D U α β lam η)) ∧
      ∀ y, cosineLift p y - polyMin p = ∑ a, ‖g a y‖ ^ 2 := by
  classical
  obtain ⟨Z, hZ⟩ := hcond.minimizers
  let S (z : Z) := integratedHessianMatrix (periodicCosineLift p) (torusRepresentative z)
  let localFactor (z : Z) (r : Fin n) := periodicLocalFactor η α (lam / 8) (S z) r z
  let exterior := torusExteriorFactor p η α β Z
  let f : ConditionedFactorIndex Z → UnitAddTorus (Fin n) → ℝ
    | none => exterior
    | some (z, r) => localFactor z r
  have ha : 0 < lam / 8 := by linarith [hcond.hessian_pos]
  have hlo : 0 < lam / 2 := by linarith [hcond.hessian_pos]
  have hmargin : 2 * (lam / 8) < lam / 2 := by linarith [hcond.hessian_pos]
  have hC : 0 ≤ U * polynomialDerivativeBase D ^ 2 := mul_nonneg hU.le (sq_nonneg _)
  have hB := polynomialDerivativeBase_nonneg D
  have hSsmooth (z : Z) (i j : Fin n) : ContDiff ℝ ∞ (fun v ↦ S z v i j) :=
    contDiff_integratedHessianMatrix_periodicCosineLift_entry p (torusRepresentative z) i j
  have hSbounds (z : Z) (v : Fin n → ℝ) (hv : ∀ i, |v i| < α) :
      Matrix.HasQuadraticBounds (lam / 2) (conditionedHessianUpper n D U / 2) (S z v) :=
    hZ.integratedHessianMatrix_hasQuadraticBounds z.property (torusRepresentative z) v
      (torusRepresentative_coe (z : UnitAddTorus (Fin n)))
      hcond.radius_pos hD hU.le hbudget hv
  have hSentries (z : Z) (y : Fin n → ℝ) (j : Fin n) (t : ℝ)
      (_hv : ∀ i, |Function.update y j t i| < α) (i k : Fin n) :
      HasGevreyDerivBoundAt (fun u ↦ S z (Function.update y j u) i k) t η
        (U * polynomialDerivativeBase D ^ 2) (polynomialDerivativeBase D) := by
    apply (integratedHessianMatrix_periodicCosineLift_coordinate_hasGevreyDerivBoundAt
      p hD hη.le hU.le hbudget (torusRepresentative z) (Function.update y j 0) i k j t
      ).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u ↦ congrArg (fun v ↦ S z v i k)
      (update_eq_zero_add_single y j u)
  have hlocalBound (z : Z) (r : Fin n) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
      HasGevreyDerivBoundAt (fun u ↦ localFactor z r
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η
        (conditionedFactorAmplitude n D U α β lam η)
        (conditionedFactorBase n D U α β lam η) := by
    have h := hasGevreyDerivBoundAt_periodicLocalFactor_update hη hcond.radius_pos
      hcond.radius_lt_half ha hlo hmargin hC hB (S z) (hSbounds z) (hSentries z) r z y j t
    exact (h.mono_base (localFactorAmplitude_nonneg ..) (localFactorBase_pos ..).le
      (localFactorBase_le_conditioned n D U α β lam η)).mono_amplitude
        (localFactorAmplitude_le_conditioned n D U α β lam η) (conditionedFactorBase_pos ..).le
  have hexteriorBound (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
      HasGevreyDerivBoundAt (fun u ↦ exterior
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η
        (conditionedFactorAmplitude n D U α β lam η)
        (conditionedFactorBase n D U α β lam η) := by
    have hh : HasGevreyDerivBoundAt (fun u ↦ centeredCosineLift p
        (fun i ↦ (Function.update y j u i : UnitAddCircle))) t η U
        (polynomialDerivativeBase D) := by
      simpa only [centeredCosineLift, cosineLift_coe, polynomialDerivativeBase] using
        (centeredPeriodicCosineLift_update_hasGevreyDerivBoundAt p hD hη.le y j t
          ).mono_amplitude hbudget hB
    have h := hZ.hasGevreyDerivBoundAt_torusExteriorFactor_update hη hcond.radius_pos
      hcond.radius_lt_half hcond.gap_pos hU.le hB y j t hh
    have hCB : 0 ≤ globalCutoffUniformAmplitude n η α * Real.sqrt U :=
      mul_nonneg (globalCutoffUniformAmplitude_pos n η hcond.radius_pos).le (Real.sqrt_nonneg _)
    have hBB : 0 ≤ exteriorFactorBase η β U (polynomialDerivativeBase D)
        (globalCutoffBase η α) := by
      unfold exteriorFactorBase
      exact mul_nonneg (by norm_num)
        ((globalCutoffBase_pos η hcond.radius_pos).le.trans (le_max_left _ _))
    exact (h.mono_base hCB hBB (exteriorFactorBase_le_conditioned n D U α β lam η)
      ).mono_amplitude (exteriorFactorAmplitude_le_conditioned n D U α β lam η)
        (conditionedFactorBase_pos ..).le
  have hlocalSquares (z : Z) (y : UnitAddTorus (Fin n)) :
      ∑ r, localFactor z r y ^ 2 = torusLocalCutoff η α z y ^ 2 * centeredCosineLift p y := by
    apply sum_sq_periodicLocalFactor hcond.radius_pos hcond.radius_lt_half (S z)
      (centeredCosineLift p) z
    intro v hv
    have h := hZ.periodicCosineLift_sub_min_eq_sum_triangularRows z.property
      (torusRepresentative z) v (torusRepresentative_coe (z : UnitAddTorus (Fin n)))
      hcond.radius_pos
      hcond.hessian_pos hD hU.le hbudget hv
    have hpoint : (fun i ↦ ((torusRepresentative (z : UnitAddTorus (Fin n)) + v) i :
        UnitAddCircle)) =
        (z : UnitAddTorus (Fin n)) + (fun i ↦ (v i : UnitAddCircle)) := by
      ext i
      simp only [Pi.add_apply, AddCircle.coe_add]
      rw [congrFun (torusRepresentative_coe (z : UnitAddTorus (Fin n))) i]
    rw [← cosineLift_coe, hpoint] at h
    exact h.symm
  apply exists_fin_complex_factors_of_real_factors f (fun y ↦ cosineLift p y - polyMin p)
    (conditionedFactorIndex_card_le hcond.radius_pos hcond.radius_lt_half Z hZ.disjoint)
  · intro a
    cases a with
    | none =>
      exact continuous_torusExteriorFactor p hη hcond.radius_pos
        hcond.radius_lt_half hcond.gap_pos Z
    | some a =>
      exact continuous_periodicLocalFactor hcond.radius_pos hcond.radius_lt_half
        ha (S a.1) (hSsmooth a.1) a.2 a.1
  · intro a
    cases a with
    | none =>
      exact contDiff_realTorusExteriorFactor p hη hcond.radius_pos
        hcond.radius_lt_half hcond.gap_pos Z
    | some a =>
      exact contDiff_realPeriodicLocalFactor hcond.radius_pos hcond.radius_lt_half
        ha (S a.1) (hSsmooth a.1) a.2 a.1
  · intro a y j t
    cases a with
    | none => exact hexteriorBound y j t
    | some a => exact hlocalBound a.1 a.2 y j t
  · intro y
    change centeredCosineLift p y = ∑ a, f a y ^ 2
    simp only [Fintype.sum_option, Fintype.sum_prod_type, f]
    simp_rw [hlocalSquares]
    rw [Finset.sum_coe_sort Z (fun z ↦ torusLocalCutoff η α z y ^ 2 * centeredCosineLift p y),
      ← Finset.sum_mul,
      hZ.torusExteriorFactor_sq hcond.radius_pos hcond.radius_lt_half hcond.gap_pos y]
    rw [← add_mul, globalExteriorCutoff_partition hcond.radius_pos Z hZ.disjoint y, one_mul]

end OptimalConvergenceRates.StretchedExponentialConvergence
