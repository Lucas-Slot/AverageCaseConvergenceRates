import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarSchurSpectral

/-!
# Finite scalar Schur factorization

Iterating the exact scalar square-completion step gives a triangular family of rows.
On a fixed positive spectral interval, their squared linear forms exactly reproduce the
matrix quadratic form.  The construction uses only the globally smooth safe scalar
operations, so it is also suitable for differentiated parameter families.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Split `Fin (n+1)` into its first coordinate and remaining coordinates. -/
def finSuccBlockEquiv (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · rfl
  right_inv i := by
    cases i with
    | inl u => cases u; rfl
    | inr j => rfl

@[simp] theorem finSuccBlockEquiv_zero (n : ℕ) :
    finSuccBlockEquiv n (0 : Fin (n + 1)) = Sum.inl () := rfl

@[simp] theorem finSuccBlockEquiv_succ (i : Fin n) :
    finSuccBlockEquiv n i.succ = Sum.inr i := rfl

@[simp] theorem finSuccBlockEquiv_symm_inl (n : ℕ) :
    (finSuccBlockEquiv n).symm (Sum.inl ()) = (0 : Fin (n + 1)) := rfl

@[simp] theorem finSuccBlockEquiv_symm_inr (i : Fin n) :
    (finSuccBlockEquiv n).symm (Sum.inr i) = i.succ := rfl

theorem dotProduct_reindex_quadratic
    {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix m m ℝ) (v : n → ℝ) :
    dotProduct v ((Matrix.reindex e e A).mulVec v) =
      dotProduct (v ∘ e) (A.mulVec (v ∘ e)) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  exact dotProduct_comp_equiv_symm v (A.mulVec (v ∘ e)) e

theorem Matrix.HasQuadraticBounds.reindex
    {m n : Type*} [Fintype m] [Fintype n]
    {lo hi : ℝ} {A : Matrix m m ℝ}
    (hA : Matrix.HasQuadraticBounds lo hi A) (e : m ≃ n) :
    Matrix.HasQuadraticBounds lo hi (Matrix.reindex e e A) := by
  refine ⟨hA.1.reindex e, ?_⟩
  intro v
  rw [dotProduct_reindex_quadratic]
  have h := hA.2 (v ∘ e)
  have hnorm : dotProduct (v ∘ e) (v ∘ e) = dotProduct v v :=
    comp_equiv_dotProduct_comp_equiv v v e
  rw [hnorm] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Put a `Fin (n+1)` matrix family into leading-scalar block form. -/
def scalarFinBlock (n : ℕ) (S : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    E → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  fun x ↦ Matrix.reindex (finSuccBlockEquiv n) (finSuccBlockEquiv n) (S x)

/-- Recursive scalar Schur rows.  Row zero is the newly extracted row; subsequent rows
are the recursively extracted rows of the Schur complement, extended by a zero in the
first coordinate. -/
def scalarTriangularRows :
    (d : ℕ) → ℝ → (E → Matrix (Fin d) (Fin d) ℝ) →
      Fin d → E → Fin d → ℝ
  | 0, _a, _S, i => Fin.elim0 i
  | n + 1, a, S, i =>
      let B := scalarFinBlock n S
      Fin.cases
        (fun x j ↦ scalarSchurFactorRow a B x (finSuccBlockEquiv n j))
        (fun r x j ↦ Fin.cases 0
          (fun k ↦ scalarTriangularRows n a (scalarSchurComplement a B) r x k) j)
        i

theorem scalarTriangularRows_exact
    (d : ℕ) {lo hi a : ℝ}
    (ha : 0 < a) (ha_lo : 2 * a ≤ lo)
    (S : E → Matrix (Fin d) (Fin d) ℝ) (x : E)
    (hS : Matrix.HasQuadraticBounds lo hi (S x))
    (w : Fin d → ℝ) :
    dotProduct w ((S x).mulVec w) =
      ∑ r : Fin d, (dotProduct (scalarTriangularRows d a S r x) w) ^ 2 := by
  induction d with
  | zero =>
      simp [dotProduct, mulVec]
  | succ n ih =>
      let e := finSuccBlockEquiv n
      let B := scalarFinBlock n S
      let C := scalarSchurComplement a B
      let v : ℝ := w 0
      let u : Fin n → ℝ := fun i ↦ w i.succ
      let wb : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ v) u
      have hB : Matrix.HasQuadraticBounds lo hi (B x) := by
        exact hS.reindex e
      have hpivot : 2 * a ≤ scalarSchurPivot B x :=
        ha_lo.trans hB.pivot_mem_Icc.1
      have hC : Matrix.HasQuadraticBounds lo hi (C x) := by
        exact scalarSchurComplement_hasQuadraticBounds
          (lt_of_lt_of_le (mul_pos two_pos ha) ha_lo) ha ha_lo hB
      have hsplit := scalarSchur_complete_square ha hB.1 hpivot v u
      have htail := ih C hC u
      have hwb : wb ∘ e = w := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · rfl
        · rfl
      have hquad : dotProduct wb ((B x).mulVec wb) =
          dotProduct w ((S x).mulVec w) := by
        rw [show B x = Matrix.reindex e e (S x) by rfl]
        rw [dotProduct_reindex_quadratic]
        rw [hwb]
      have hrow0 :
          dotProduct (scalarTriangularRows (n + 1) a S 0 x) w =
            dotProduct (scalarSchurFactorRow a B x) wb := by
        change dotProduct ((scalarSchurFactorRow a B x) ∘ e) w = _
        rw [← hwb]
        exact comp_equiv_dotProduct_comp_equiv
          (scalarSchurFactorRow a B x) wb e
      have hrowTail (r : Fin n) :
          dotProduct (scalarTriangularRows (n + 1) a S r.succ x) w =
            dotProduct (scalarTriangularRows n a C r x) u := by
        simp only [scalarTriangularRows]
        simp [dotProduct, Fin.sum_univ_succ, u]
        rfl
      rw [← hquad, hsplit, Fin.sum_univ_succ, hrow0]
      simp_rw [hrowTail]
      rw [← htail]

/-- A single deterministic budget for every coefficient of every recursively extracted row. -/
def scalarTriangularJetBudget (d q : ℕ) (a hi M : ℝ) (ha : 0 < a) : ℝ :=
  match d with
  | 0 => 0
  | n + 1 =>
      let R := safeReciprocalJetBudget q a hi M ha
      let B := safeSqrtJetBudget q a hi M ha
      let Mtail := scalarSchurComplementJetBudget q M R
      let Mrow := scalarSchurRowJetBudget q M R B
      max 0 (max Mrow (scalarTriangularJetBudget n q a hi Mtail ha))

theorem scalarTriangularJetBudget_nonneg
    (d q : ℕ) (a hi M : ℝ) (ha : 0 < a) :
    0 ≤ scalarTriangularJetBudget d q a hi M ha := by
  cases d with
  | zero => simp [scalarTriangularJetBudget]
  | succ n => exact le_max_left _ _

/-- All coefficients of all scalar Schur rows have one scale-aware jet budget. -/
theorem scalarTriangularRows_entry_hasScaledJetBoundAt
    (d q : ℕ) {t M lo hi a : ℝ}
    (ha : 0 < a) (ha_lo : 2 * a ≤ lo)
    (S : E → Matrix (Fin d) (Fin d) ℝ) (x : E)
    (hentries : ∀ i j, HasScaledJetBoundAt q t M (fun y ↦ S y i j) x)
    (hS : Matrix.HasQuadraticBounds lo hi (S x))
    (r i : Fin d) :
    HasScaledJetBoundAt q t (scalarTriangularJetBudget d q a hi M ha)
      (fun y ↦ scalarTriangularRows d a S r y i) x := by
  induction d generalizing M with
  | zero => exact Fin.elim0 r
  | succ n ih =>
      let e := finSuccBlockEquiv n
      let B := scalarFinBlock n S
      let C := scalarSchurComplement a B
      let R := safeReciprocalJetBudget q a hi M ha
      let Bs := safeSqrtJetBudget q a hi M ha
      let Mtail := scalarSchurComplementJetBudget q M R
      let Mrow := scalarSchurRowJetBudget q M R Bs
      let Mout := max 0 (max Mrow (scalarTriangularJetBudget n q a hi Mtail ha))
      have hB : Matrix.HasQuadraticBounds lo hi (B x) := hS.reindex e
      have hpivot : scalarSchurPivot B x ∈ Set.Icc (2 * a) hi := by
        have hp := hB.pivot_mem_Icc
        exact ⟨ha_lo.trans hp.1, hp.2⟩
      have hBentries (j k : Unit ⊕ Fin n) :
          HasScaledJetBoundAt q t M (fun y ↦ B y j k) x := by
        simpa [B, scalarFinBlock, Matrix.reindex_apply] using
          hentries (e.symm j) (e.symm k)
      have hC : Matrix.HasQuadraticBounds lo hi (C x) := by
        exact scalarSchurComplement_hasQuadraticBounds
          (lt_of_lt_of_le (mul_pos two_pos ha) ha_lo) ha ha_lo hB
      have hCentries (j k : Fin n) :
          HasScaledJetBoundAt q t Mtail (fun y ↦ C y j k) x := by
        simpa [C, Mtail, R] using
          HasScaledJetBoundAt.scalarSchurComplement_entry hBentries ha hpivot j k
      change HasScaledJetBoundAt q t Mout
        (fun y ↦ scalarTriangularRows (n + 1) a S r y i) x
      refine Fin.cases ?_ (fun rtail ↦ ?_) r
      · have hrow := HasScaledJetBoundAt.scalarSchurFactorRow_entry hBentries ha hpivot (e i)
        have hrow_le : Mrow ≤ Mout := by
          exact le_trans (le_max_left _ _) (le_max_right _ _)
        simpa [scalarTriangularRows, B, Mrow, R, Bs] using
          hrow.mono_budget hrow_le
      · refine Fin.cases ?_ (fun itail ↦ ?_) i
        · have ht : 0 < t := (hentries 0 0).2.1
          have hMout : 0 ≤ Mout := by
            dsimp [Mout]
            exact le_max_left _ _
          have hzero : HasScaledJetBoundAt q t Mout (fun _ : E ↦ (0 : ℝ)) x :=
            hasScaledJetBoundAt_const ht hMout (by simpa using hMout)
          simpa [scalarTriangularRows] using hzero
        · have htail := ih C hCentries hC rtail itail
          have htail_le :
              scalarTriangularJetBudget n q a hi Mtail ha ≤ Mout := by
            exact le_trans (le_max_right _ _) (le_max_right _ _)
          simpa [scalarTriangularRows, C] using
            htail.mono_budget htail_le

end OptimalConvergenceRates.AverageCase.UpperBounds
