import OptimalConvergenceRates.StretchedExponentialConvergence.GevreyScalar
import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarTriangularFactor

/-!
# Explicit Gevrey bounds for scalar triangular matrix factors

The scalar Schur factorization uses safe reciprocal and square-root functions. At a
strictly positive pivot margin these functions agree locally with the true operations,
so all-order derivative estimates follow from explicit Gevrey closure constants.
-/

open Matrix Finset
open scoped ContDiff Topology

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

/-- Base after multiplying one matrix entry by the reciprocal pivot. -/
def schurPairBase (lo C B : ℝ) : ℝ := 2 * max B (B * (1 + C / lo))

/-- Amplitude of an entry of the Schur complement. -/
def schurTailAmplitude (lo C : ℝ) : ℝ := C + C * C / lo

/-- Base of an entry of the Schur complement. -/
def schurTailBase (lo C B : ℝ) : ℝ := max B (2 * max (schurPairBase lo C B) B)

/-- Uniform amplitude of the newly extracted scalar Schur row. -/
def schurRowAmplitude (lo C : ℝ) : ℝ :=
  max (Real.sqrt C) ((C * lo⁻¹) * Real.sqrt C)

/-- Uniform base of the newly extracted scalar Schur row. -/
def schurRowBase (η lo C B : ℝ) : ℝ :=
  max (sqrtGevreyBase η C B lo)
    (2 * max (schurPairBase lo C B) (sqrtGevreyBase η C B lo))

theorem schurPairBase_nonneg {lo C B : ℝ} (_hlo : 0 < lo) (_hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ schurPairBase lo C B := by unfold schurPairBase; positivity

theorem schurTailAmplitude_nonneg {lo C : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C) :
    0 ≤ schurTailAmplitude lo C := by unfold schurTailAmplitude; positivity

theorem schurTailBase_nonneg {lo C B : ℝ} (hB : 0 ≤ B) :
    0 ≤ schurTailBase lo C B := hB.trans (le_max_left _ _)

theorem schurRowAmplitude_nonneg (lo C : ℝ) : 0 ≤ schurRowAmplitude lo C :=
  (Real.sqrt_nonneg C).trans (le_max_left _ _)

theorem sqrtGevreyBase_nonneg {η lo C B : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ sqrtGevreyBase η C B lo := by unfold sqrtGevreyBase; positivity

theorem schurRowBase_nonneg {η lo C B : ℝ} (hlo : 0 < lo) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ schurRowBase η lo C B :=
  (sqrtGevreyBase_nonneg hlo hC hB).trans (le_max_left _ _)

/-- A strict pivot margin removes the safe reciprocal without changing any derivative. -/
theorem HasGevreyDerivBoundAt.safeReciprocal_of_margin
    {f : ℝ → ℝ} {x η C B lo a : ℝ} (hf : HasGevreyDerivBoundAt f x η C B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hlo : 0 < lo) (ha : 0 < a)
    (hmargin : 2 * a < lo) (hx : lo ≤ f x) :
    HasGevreyDerivBoundAt (fun y ↦ safeReciprocal a (f y)) x η lo⁻¹
      (B * (1 + C / lo)) := by
  apply (hf.inv hη hC hB hlo hx).congr_of_eventuallyEq
  filter_upwards [hf.smooth.continuousAt.eventually
    (lt_mem_nhds (hmargin.trans_le hx))] with y hy
  exact safeReciprocal_eq_inv ha hy.le

/-- A strict pivot margin removes the safe square root without changing any derivative. -/
theorem HasGevreyDerivBoundAt.safeSqrt_of_margin
    {f : ℝ → ℝ} {x η C B lo a : ℝ} (hf : HasGevreyDerivBoundAt f x η C B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hlo : 0 < lo) (ha : 0 < a)
    (hmargin : 2 * a < lo) (hx : lo ≤ f x) :
    HasGevreyDerivBoundAt (fun y ↦ safeSqrt a (f y)) x η (Real.sqrt C)
      (sqrtGevreyBase η C B lo) := by
  apply (hf.sqrt hη hC hB hlo hx).congr_of_eventuallyEq
  filter_upwards [hf.smooth.continuousAt.eventually
    (lt_mem_nhds (hmargin.trans_le hx))] with y hy
  exact safeSqrt_eq_sqrt ha hy.le

theorem scalarSchurComplement_entry_hasGevreyDerivBoundAt {ι : Type*}
    {S : ℝ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {x η C B lo a : ℝ}
    (hentries : ∀ i j, HasGevreyDerivBoundAt (fun t ↦ S t i j) x η C B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hlo : 0 < lo) (ha : 0 < a)
    (hmargin : 2 * a < lo) (hpivot : lo ≤ scalarSchurPivot S x) (i j : ι) :
    HasGevreyDerivBoundAt (fun t ↦ scalarSchurComplement a S t i j) x η
      (schurTailAmplitude lo C) (schurTailBase lo C B) := by
  have hp : HasGevreyDerivBoundAt (scalarSchurPivot S) x η C B :=
    hentries (Sum.inl ()) (Sum.inl ())
  have hinv := hp.safeReciprocal_of_margin hη hC hB hlo ha hmargin hpivot
  have hpair := (hentries (Sum.inr i) (Sum.inl ())).mul_max hinv hη hC
    (inv_nonneg.mpr hlo.le) hB (by positivity)
  have hcorrection := hpair.mul_max (hentries (Sum.inl ()) (Sum.inr j)) hη
    (by positivity) hC (schurPairBase_nonneg hlo hC hB) hB
  have htail := (hentries (Sum.inr i) (Sum.inr j)).add_max hcorrection.neg hC
    (by positivity) hB (by positivity)
  have hamp : C + (C * lo⁻¹) * C = schurTailAmplitude lo C := by
    unfold schurTailAmplitude
    ring
  simpa only [scalarSchurComplement, sub_eq_add_neg, hamp, schurTailBase, schurPairBase] using htail

theorem scalarSchurFactorRow_entry_hasGevreyDerivBoundAt {ι : Type*}
    {S : ℝ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {x η C B lo a : ℝ}
    (hentries : ∀ i j, HasGevreyDerivBoundAt (fun t ↦ S t i j) x η C B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hlo : 0 < lo) (ha : 0 < a)
    (hmargin : 2 * a < lo) (hpivot : lo ≤ scalarSchurPivot S x) (i : Unit ⊕ ι) :
    HasGevreyDerivBoundAt (fun t ↦ scalarSchurFactorRow a S t i) x η
      (schurRowAmplitude lo C) (schurRowBase η lo C B) := by
  have hp : HasGevreyDerivBoundAt (scalarSchurPivot S) x η C B :=
    hentries (Sum.inl ()) (Sum.inl ())
  have hsqrt := hp.safeSqrt_of_margin hη hC hB hlo ha hmargin hpivot
  have hinv := hp.safeReciprocal_of_margin hη hC hB hlo ha hmargin hpivot
  cases i with
  | inl u =>
      exact (hsqrt.mono_amplitude (le_max_left _ _) (sqrtGevreyBase_nonneg hlo hC hB)).mono_base
        (schurRowAmplitude_nonneg lo C) (sqrtGevreyBase_nonneg hlo hC hB) (le_max_left _ _)
  | inr i =>
      have hpair := (hentries (Sum.inl ()) (Sum.inr i)).mul_max hinv hη hC
        (inv_nonneg.mpr hlo.le) hB (by positivity)
      have hrow := hpair.mul_max hsqrt hη (by positivity) (Real.sqrt_nonneg C)
        (schurPairBase_nonneg hlo hC hB) (sqrtGevreyBase_nonneg hlo hC hB)
      exact (hrow.mono_amplitude (le_max_right _ _) (by positivity)).mono_base
        (schurRowAmplitude_nonneg lo C) (by positivity) (le_max_right _ _)

/-- Parameter-only amplitude recurrence for all rows of a triangular factor. -/
def triangularGevreyAmplitude : ℕ → ℝ → ℝ → ℝ
  | 0, _lo, _C => 0
  | d + 1, lo, C =>
      max (schurRowAmplitude lo C)
        (triangularGevreyAmplitude d lo (schurTailAmplitude lo C))

/-- Parameter-only base recurrence for all rows of a triangular factor. -/
def triangularGevreyBase : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _η, _lo, _C, _B => 0
  | d + 1, η, lo, C, B =>
      max (schurRowBase η lo C B)
        (triangularGevreyBase d η lo (schurTailAmplitude lo C) (schurTailBase lo C B))

theorem triangularGevreyAmplitude_nonneg (d : ℕ) (lo C : ℝ) :
    0 ≤ triangularGevreyAmplitude d lo C := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact (schurRowAmplitude_nonneg lo C).trans (le_max_left _ _)

theorem triangularGevreyBase_nonneg (d : ℕ) {η lo C B : ℝ}
    (hlo : 0 < lo) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    0 ≤ triangularGevreyBase d η lo C B := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact (schurRowBase_nonneg hlo hC hB).trans (le_max_left _ _)

/-- All triangular-factor entries have uniform all-order Gevrey bounds.

The safety parameter and the upper spectral endpoint do not occur in either bound.
The strict safety margin is used only to identify the safe scalar operations locally.
-/
theorem scalarTriangularRows_entry_hasGevreyDerivBoundAt
    (d : ℕ) {x η C B lo hi a : ℝ} (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hentries : ∀ i j, HasGevreyDerivBoundAt (fun t ↦ S t i j) x η C B)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hB : 0 ≤ B) (hlo : 0 < lo) (ha : 0 < a)
    (hmargin : 2 * a < lo) (hS : Matrix.HasQuadraticBounds lo hi (S x)) (r i : Fin d) :
    HasGevreyDerivBoundAt (fun t ↦ scalarTriangularRows d a S r t i) x η
      (triangularGevreyAmplitude d lo C) (triangularGevreyBase d η lo C B) := by
  induction d generalizing C B with
  | zero => exact Fin.elim0 r
  | succ d ih =>
      let e := finSuccBlockEquiv d
      let SB := scalarFinBlock d S
      let ST := scalarSchurComplement a SB
      have hSB : Matrix.HasQuadraticBounds lo hi (SB x) := hS.reindex e
      have hSBentries (j k : Unit ⊕ Fin d) :
          HasGevreyDerivBoundAt (fun t ↦ SB t j k) x η C B := by
        simpa only [SB, e, scalarFinBlock, Matrix.reindex_apply, Matrix.submatrix_apply] using
          hentries (e.symm j) (e.symm k)
      have hST : Matrix.HasQuadraticBounds lo hi (ST x) :=
        scalarSchurComplement_hasQuadraticBounds hlo ha hmargin.le hSB
      have hSTentries (j k : Fin d) :
          HasGevreyDerivBoundAt (fun t ↦ ST t j k) x η
            (schurTailAmplitude lo C) (schurTailBase lo C B) :=
        scalarSchurComplement_entry_hasGevreyDerivBoundAt hSBentries hη hC hB hlo ha
          hmargin hSB.pivot_mem_Icc.1 j k
      have hBout : 0 ≤ triangularGevreyBase (d + 1) η lo C B :=
        triangularGevreyBase_nonneg _ hlo hC hB
      have hCout := triangularGevreyAmplitude_nonneg (d + 1) lo C
      refine Fin.cases ?_ (fun rtail ↦ ?_) r
      · have hrow := scalarSchurFactorRow_entry_hasGevreyDerivBoundAt hSBentries
          hη hC hB hlo ha hmargin hSB.pivot_mem_Icc.1 (e i)
        have hrow' := (hrow.mono_amplitude
          (le_max_left (schurRowAmplitude lo C) _)
          (schurRowBase_nonneg hlo hC hB)).mono_base
          (B' := triangularGevreyBase (d + 1) η lo C B) hCout
          (schurRowBase_nonneg hlo hC hB) (le_max_left (schurRowBase η lo C B) _)
        simpa only [scalarTriangularRows, Fin.cases_zero, SB, e,
          triangularGevreyAmplitude] using hrow'
      · refine Fin.cases ?_ (fun itail ↦ ?_) i
        · have hzero := (HasGevreyDerivBoundAt.const 0 x η
            (triangularGevreyBase (d + 1) η lo C B) hBout).mono_amplitude
              (by simpa using hCout) hBout
          simpa only [scalarTriangularRows, Fin.cases_succ, Fin.cases_zero] using hzero
        · have htail := ih ST hSTentries (schurTailAmplitude_nonneg hlo hC)
            (schurTailBase_nonneg hB) hST rtail itail
          have htail' := (htail.mono_amplitude (le_max_right (schurRowAmplitude lo C) _)
            (triangularGevreyBase_nonneg _ hlo (schurTailAmplitude_nonneg hlo hC)
              (schurTailBase_nonneg hB))).mono_base
                (B' := triangularGevreyBase (d + 1) η lo C B) hCout
                (triangularGevreyBase_nonneg _ hlo (schurTailAmplitude_nonneg hlo hC)
                  (schurTailBase_nonneg hB)) (le_max_right (schurRowBase η lo C B) _)
          simpa only [scalarTriangularRows, Fin.cases_succ, ST, SB,
            triangularGevreyAmplitude, triangularGevreyBase] using htail'

end OptimalConvergenceRates.StretchedExponentialConvergence
