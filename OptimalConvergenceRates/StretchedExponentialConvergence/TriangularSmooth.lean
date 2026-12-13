import OptimalConvergenceRates.StretchedExponentialConvergence.ExteriorFactor

/-!
# Smoothness and substitution for triangular factors

The safe scalar operations make the triangular rows globally smooth even away from
the spectral region. Quantitative estimates are still taken only in that region.
-/

noncomputable section

open Matrix
open scoped ContDiff

namespace OptimalConvergenceRates.StretchedExponentialConvergence

open AverageCase.UpperBounds

variable {E F : Type*}

theorem contDiff_safeReciprocal_infty {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ∞ (safeReciprocal a) := contDiff_infty.mpr (safeReciprocal_contDiff ha)

/-- Triangular rows depend only on the matrix at the evaluation point. -/
theorem scalarTriangularRows_congr_at (d : ℕ) (a : ℝ)
    (S : E → Matrix (Fin d) (Fin d) ℝ) (T : F → Matrix (Fin d) (Fin d) ℝ)
    (x : E) (y : F) (hST : S x = T y) (r i : Fin d) :
    scalarTriangularRows d a S r x i = scalarTriangularRows d a T r y i := by
  induction d with
  | zero => exact Fin.elim0 r
  | succ d ih =>
      have hblock : scalarFinBlock d S x = scalarFinBlock d T y := by
        simp only [scalarFinBlock, hST]
      have htail : scalarSchurComplement a (scalarFinBlock d S) x =
          scalarSchurComplement a (scalarFinBlock d T) y := by
        ext i j
        change scalarFinBlock d S x (Sum.inr i) (Sum.inr j) -
          (scalarFinBlock d S x (Sum.inr i) (Sum.inl ()) *
            safeReciprocal a (scalarFinBlock d S x (Sum.inl ()) (Sum.inl ()))) *
              scalarFinBlock d S x (Sum.inl ()) (Sum.inr j) = _
        rw [hblock]
        rfl
      refine Fin.cases ?_ (fun rtail ↦ ?_) r
      · simp only [scalarTriangularRows, Fin.cases_zero, scalarSchurFactorRow,
          scalarSchurPivot, hblock]
      · refine Fin.cases ?_ (fun itail ↦ ?_) i
        · rfl
        · exact ih _ _ htail rtail itail

/-- Arbitrary substitution commutes with the pointwise triangular construction. -/
theorem scalarTriangularRows_comp (d : ℕ) (a : ℝ)
    (S : E → Matrix (Fin d) (Fin d) ℝ) (φ : F → E) (r i : Fin d) (x : F) :
    scalarTriangularRows d a (S ∘ φ) r x i = scalarTriangularRows d a S r (φ x) i :=
  scalarTriangularRows_congr_at d a _ _ x (φ x) rfl r i

/-- Every matrix entry being smooth suffices for smoothness of all triangular rows. -/
theorem contDiff_scalarTriangularRows_entry [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {a : ℝ} (ha : 0 < a)
    (S : E → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r i : Fin d) :
    ContDiff ℝ ∞ (fun x ↦ scalarTriangularRows d a S r x i) := by
  induction d with
  | zero => exact Fin.elim0 r
  | succ d ih =>
      let B := scalarFinBlock d S
      have hB (i j : Unit ⊕ Fin d) : ContDiff ℝ ∞ (fun x ↦ B x i j) := by
        exact hS _ _
      have hp : ContDiff ℝ ∞ (scalarSchurPivot B) := hB _ _
      have hinv := (contDiff_safeReciprocal_infty ha).comp hp
      have hsqrt := (contDiff_safeSqrt_infty ha).comp hp
      have htail (i j : Fin d) :
          ContDiff ℝ ∞ (fun x ↦ scalarSchurComplement a B x i j) :=
        (hB _ _).sub (((hB _ _).mul hinv).mul (hB _ _))
      have hrow (i : Unit ⊕ Fin d) :
          ContDiff ℝ ∞ (fun x ↦ scalarSchurFactorRow a B x i) := by
        cases i with
        | inl u => exact hsqrt
        | inr j => exact ((hB _ _).mul hinv).mul hsqrt
      refine Fin.cases ?_ (fun rtail ↦ ?_) r
      · exact hrow _
      · refine Fin.cases ?_ (fun itail ↦ ?_) i
        · exact contDiff_const
        · exact ih _ htail rtail itail

/-- The triangular linear forms are globally smooth. -/
theorem contDiff_scalarTriangularRows_dotProduct (d : ℕ) {a : ℝ} (ha : 0 < a)
    (S : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (fun x ↦ S x i j)) (r : Fin d) :
    ContDiff ℝ ∞ (fun x ↦ dotProduct (scalarTriangularRows d a S r x) x) := by
  apply ContDiff.sum
  intro i _
  exact (contDiff_scalarTriangularRows_entry d ha S hS r i).mul
    (contDiff_apply ℝ (fun _ ↦ ℝ) i)

end OptimalConvergenceRates.StretchedExponentialConvergence
