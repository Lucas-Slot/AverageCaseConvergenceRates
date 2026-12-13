import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledScalarBudgets
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# One scalar Schur-elimination step with scale-aware jets

The leading pivot is regularized by globally smooth reciprocal and square-root functions.
On the fixed positive spectral interval these are the ordinary scalar operations. Every
entry of the Schur complement and extracted factor row retains a scale-`t` jet bound whose
constant is an explicit function of the incoming budget.
-/

open Matrix

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem HasScaledJetBoundAt.mono_budget {q : ℕ} {t M N : ℝ}
    {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x) (hMN : M ≤ N) :
    HasScaledJetBoundAt q t N f x := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1.trans hMN, ?_⟩
  intro j hj
  exact (hf.2.2.2 j hj).trans hMN

/-- The leading scalar pivot of a block-indexed matrix function. -/
def scalarSchurPivot (S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (x : E) : ℝ :=
  S x (Sum.inl ()) (Sum.inl ())

/-- The scalar Schur complement, using the safe reciprocal of the pivot. -/
def scalarSchurComplement (a : ℝ)
    (S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (x : E) :
    Matrix ι ι ℝ :=
  fun i j ↦
    S x (Sum.inr i) (Sum.inr j) -
      (S x (Sum.inr i) (Sum.inl ()) *
        safeReciprocal a (scalarSchurPivot S x)) *
          S x (Sum.inl ()) (Sum.inr j)

/-- The row extracted in one scalar square-completion step. -/
def scalarSchurFactorRow (a : ℝ)
    (S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) (x : E) :
    (Unit ⊕ ι) → ℝ :=
  Sum.elim
    (fun _ ↦ safeSqrt a (scalarSchurPivot S x))
    (fun j ↦
      (S x (Sum.inl ()) (Sum.inr j) *
        safeReciprocal a (scalarSchurPivot S x)) *
          safeSqrt a (scalarSchurPivot S x))

/-- Deterministic outgoing budget for a Schur-complement entry. -/
def scalarSchurComplementJetBudget (q : ℕ) (M R : ℝ) : ℝ :=
  M + (2 : ℝ) ^ q * ((2 : ℝ) ^ q * M * R) * M

/-- Deterministic outgoing budget for an off-diagonal extracted-row entry. -/
def scalarSchurRowTailJetBudget (q : ℕ) (M R B : ℝ) : ℝ :=
  (2 : ℝ) ^ q * ((2 : ℝ) ^ q * M * R) * B

/-- One budget controls both the diagonal and off-diagonal entries of the extracted row. -/
def scalarSchurRowJetBudget (q : ℕ) (M R B : ℝ) : ℝ :=
  max B (scalarSchurRowTailJetBudget q M R B)

theorem scalarSchurComplement_isHermitian
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {a : ℝ} {x : E} (hS : (S x).IsHermitian) :
    (scalarSchurComplement a S x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [scalarSchurComplement, starRingEnd_apply, star_id_of_comm]
  have hD := hS.apply (Sum.inr i) (Sum.inr j)
  have hC := hS.apply (Sum.inr i) (Sum.inl ())
  have hB := hS.apply (Sum.inl ()) (Sum.inr j)
  simp only [starRingEnd_apply, star_id_of_comm] at hD hC hB
  rw [hD, hC, hB]
  ring

/-- Entrywise scale-aware jets pass through one scalar Schur-complement step. -/
theorem HasScaledJetBoundAt.scalarSchurComplement_entry
    {q : ℕ} {t M a hi : ℝ}
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {x : E}
    (hentries : ∀ i j, HasScaledJetBoundAt q t M (fun y ↦ S y i j) x)
    (ha : 0 < a)
    (hpivot : scalarSchurPivot S x ∈ Set.Icc (2 * a) hi)
    (i j : ι) :
    HasScaledJetBoundAt q t
      (scalarSchurComplementJetBudget q M
        (safeReciprocalJetBudget q a hi M ha))
      (fun y ↦ scalarSchurComplement a S y i j) x := by
  let R := safeReciprocalJetBudget q a hi M ha
  have hp : HasScaledJetBoundAt q t M (scalarSchurPivot S) x :=
    hentries (Sum.inl ()) (Sum.inl ())
  have hrecip : HasScaledJetBoundAt q t R
      (fun y ↦ OptimalConvergenceRates.AverageCase.UpperBounds.safeReciprocal a (scalarSchurPivot S y)) x :=
    hp.safeReciprocal_budget ha hpivot
  have hleft := hentries (Sum.inr i) (Sum.inl ())
  have hright := hentries (Sum.inl ()) (Sum.inr j)
  have htail := hentries (Sum.inr i) (Sum.inr j)
  exact htail.sub ((hleft.mul hrecip).mul hright)

/-- Every entry of the extracted factor row has one deterministic scale-aware budget. -/
theorem HasScaledJetBoundAt.scalarSchurFactorRow_entry
    {q : ℕ} {t M a hi : ℝ}
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ} {x : E}
    (hentries : ∀ i j, HasScaledJetBoundAt q t M (fun y ↦ S y i j) x)
    (ha : 0 < a)
    (hpivot : scalarSchurPivot S x ∈ Set.Icc (2 * a) hi)
    (i : Unit ⊕ ι) :
    HasScaledJetBoundAt q t
      (scalarSchurRowJetBudget q M
        (safeReciprocalJetBudget q a hi M ha)
        (safeSqrtJetBudget q a hi M ha))
      (fun y ↦ scalarSchurFactorRow a S y i) x := by
  let R := safeReciprocalJetBudget q a hi M ha
  let B := safeSqrtJetBudget q a hi M ha
  have hp : HasScaledJetBoundAt q t M (scalarSchurPivot S) x :=
    hentries (Sum.inl ()) (Sum.inl ())
  have hrecip : HasScaledJetBoundAt q t R
      (fun y ↦ OptimalConvergenceRates.AverageCase.UpperBounds.safeReciprocal a (scalarSchurPivot S y)) x :=
    hp.safeReciprocal_budget ha hpivot
  have hsqrt : HasScaledJetBoundAt q t B
      (fun y ↦ OptimalConvergenceRates.AverageCase.UpperBounds.safeSqrt a (scalarSchurPivot S y)) x :=
    hp.safeSqrt_budget ha hpivot
  cases i with
  | inl u =>
      rcases u with ⟨⟩
      exact hsqrt.mono_budget (le_max_left _ _)
  | inr j =>
      have hright := hentries (Sum.inl ()) (Sum.inr j)
      exact ((hright.mul hrecip).mul hsqrt).mono_budget (le_max_right _ _)

end OptimalConvergenceRates.AverageCase.UpperBounds
