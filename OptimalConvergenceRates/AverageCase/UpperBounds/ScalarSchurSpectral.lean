import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarSchurExact
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Spectral interval preservation under scalar Schur elimination

Quadratic lower and upper bounds are expressed without choosing eigenvectors. The leading
pivot lies in the same interval, and completing the square shows that the scalar Schur
complement inherits that interval exactly.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- Coordinate-free lower and upper quadratic bounds for a real symmetric matrix. -/
def Matrix.HasQuadraticBounds {ι : Type*} [Fintype ι]
    (lo hi : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  A.IsHermitian ∧ ∀ v : ι → ℝ,
    lo * dotProduct v v ≤ dotProduct v (A.mulVec v) ∧
      dotProduct v (A.mulVec v) ≤ hi * dotProduct v v

theorem Matrix.HasQuadraticBounds.pivot_mem_Icc
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {lo hi : ℝ} {x : E}
    (hS : Matrix.HasQuadraticBounds lo hi (S x)) :
    scalarSchurPivot S x ∈ Set.Icc lo hi := by
  let e : (Unit ⊕ ι) → ℝ :=
    Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hedot : dotProduct e e = 1 := by
    simp [e, dotProduct, Fintype.sum_sum_type]
  have hequad : dotProduct e ((S x).mulVec e) = scalarSchurPivot S x := by
    simp [e, dotProduct, mulVec, Fintype.sum_sum_type, scalarSchurPivot]
  have h := hS.2 e
  simpa [hedot, hequad] using h

theorem scalarSchurFactorRow_dot_eq
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {a : ℝ} {x : E} (ha : 0 < a)
    (hpivot : 2 * a ≤ scalarSchurPivot S x)
    (v : ℝ) (u : ι → ℝ) :
    dotProduct (scalarSchurFactorRow a S x)
        (Sum.elim (fun _ : Unit ↦ v) u) =
      Real.sqrt (scalarSchurPivot S x) *
        (v + (scalarSchurPivot S x)⁻¹ *
          ∑ i : ι, S x (Sum.inl ()) (Sum.inr i) * u i) := by
  let p := scalarSchurPivot S x
  have hinv : safeReciprocal a p = p⁻¹ :=
    safeReciprocal_eq_inv ha hpivot
  have hsqrt : safeSqrt a p = Real.sqrt p :=
    safeSqrt_eq_sqrt ha hpivot
  simp only [dotProduct, Fintype.sum_sum_type, scalarSchurFactorRow,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  change safeSqrt a p * v +
      ∑ i : ι, (S x (Sum.inl ()) (Sum.inr i) *
        safeReciprocal a p) * safeSqrt a p * u i = _
  rw [hinv, hsqrt]
  change Real.sqrt p * v +
      ∑ i : ι, (S x (Sum.inl ()) (Sum.inr i) * p⁻¹) *
        Real.sqrt p * u i =
    Real.sqrt p * (v + p⁻¹ *
      ∑ i : ι, S x (Sum.inl ()) (Sum.inr i) * u i)
  have hsum :
      (∑ i : ι, (S x (Sum.inl ()) (Sum.inr i) * p⁻¹) *
        Real.sqrt p * u i) =
      Real.sqrt p * (p⁻¹ *
        ∑ i : ι, S x (Sum.inl ()) (Sum.inr i) * u i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hsum]
  ring

theorem scalarSchurComplement_hasQuadraticBounds
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {lo hi a : ℝ} {x : E}
    (hlo : 0 < lo) (ha : 0 < a) (ha_lo : 2 * a ≤ lo)
    (hS : Matrix.HasQuadraticBounds lo hi (S x)) :
    Matrix.HasQuadraticBounds lo hi (scalarSchurComplement a S x) := by
  have hpivotIcc := hS.pivot_mem_Icc
  have hpivot : 2 * a ≤ scalarSchurPivot S x :=
    ha_lo.trans hpivotIcc.1
  refine ⟨scalarSchurComplement_isHermitian hS.1, ?_⟩
  intro u
  let b : ℝ := ∑ i : ι, S x (Sum.inl ()) (Sum.inr i) * u i
  let vmin : ℝ := -(scalarSchurPivot S x)⁻¹ * b
  let wmin : (Unit ⊕ ι) → ℝ := Sum.elim (fun _ ↦ vmin) u
  let wzero : (Unit ⊕ ι) → ℝ := Sum.elim (fun _ ↦ 0) u
  have hnorm_min : dotProduct wmin wmin = vmin ^ 2 + dotProduct u u := by
    simp [wmin, dotProduct, Fintype.sum_sum_type, sq]
  have hnorm_zero : dotProduct wzero wzero = dotProduct u u := by
    simp [wzero, dotProduct, Fintype.sum_sum_type]
  have hrow_min :
      dotProduct (scalarSchurFactorRow a S x) wmin = 0 := by
    rw [scalarSchurFactorRow_dot_eq ha hpivot]
    dsimp [wmin, vmin, b]
    ring
  have hsplit_min := scalarSchur_complete_square
    ha hS.1 hpivot vmin u
  have hlower_full := (hS.2 wmin).1
  have hlower :
      lo * (vmin ^ 2 + dotProduct u u) ≤
        dotProduct u ((scalarSchurComplement a S x).mulVec u) := by
    rw [← hnorm_min]
    calc
      lo * dotProduct wmin wmin ≤ dotProduct wmin ((S x).mulVec wmin) :=
        hlower_full
      _ = dotProduct (scalarSchurFactorRow a S x) wmin ^ 2 +
          dotProduct u ((scalarSchurComplement a S x).mulVec u) := hsplit_min
      _ = dotProduct u ((scalarSchurComplement a S x).mulVec u) := by
        rw [hrow_min]
        ring
  have hvnonneg : 0 ≤ lo * vmin ^ 2 :=
    mul_nonneg hlo.le (sq_nonneg vmin)
  have hlower_tail :
      lo * dotProduct u u ≤
        dotProduct u ((scalarSchurComplement a S x).mulVec u) := by
    nlinarith
  have hsplit_zero := scalarSchur_complete_square
    ha hS.1 hpivot 0 u
  have hupper_full := (hS.2 wzero).2
  have hrow_nonneg :
      0 ≤ dotProduct (scalarSchurFactorRow a S x) wzero ^ 2 :=
    sq_nonneg _
  have hupper_tail :
      dotProduct u ((scalarSchurComplement a S x).mulVec u) ≤
        hi * dotProduct u u := by
    have hschur_le :
        dotProduct u ((scalarSchurComplement a S x).mulVec u) ≤
          dotProduct wzero ((S x).mulVec wzero) := by
      rw [hsplit_zero]
      linarith
    exact hschur_le.trans (by simpa [hnorm_zero] using hupper_full)
  exact ⟨hlower_tail, hupper_tail⟩

end OptimalConvergenceRates.AverageCase.UpperBounds
