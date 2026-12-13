import OptimalConvergenceRates.AverageCase.UpperBounds.ScalarSchurJets

/-!
# Exact scalar Schur square completion

On the positive spectral interval the safe scalar operations are the ordinary reciprocal
and square root. The extracted row and Schur complement therefore give an exact quadratic
identity.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem scalarSchur_complete_square
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {a : ℝ} {x : E} (ha : 0 < a)
    (hS : (S x).IsHermitian)
    (hpivot : 2 * a ≤ scalarSchurPivot S x)
    (v : ℝ) (u : ι → ℝ) :
    dotProduct (Sum.elim (fun _ : Unit ↦ v) u)
        ((S x).mulVec (Sum.elim (fun _ : Unit ↦ v) u)) =
      (dotProduct (scalarSchurFactorRow a S x)
        (Sum.elim (fun _ : Unit ↦ v) u)) ^ 2 +
      dotProduct u ((scalarSchurComplement a S x).mulVec u) := by
  let p := scalarSchurPivot S x
  have hp : 0 < p := by
    dsimp [p]
    linarith
  have hinv : safeReciprocal a p = p⁻¹ :=
    safeReciprocal_eq_inv ha hpivot
  have hsqrt : safeSqrt a p = Real.sqrt p :=
    safeSqrt_eq_sqrt ha hpivot
  have hsqrt_sq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp.le
  have hinv' : safeReciprocal a (S x (Sum.inl ()) (Sum.inl ())) =
      (S x (Sum.inl ()) (Sum.inl ()))⁻¹ := by
    simpa [p, scalarSchurPivot] using hinv
  have hsqrt' : safeSqrt a (S x (Sum.inl ()) (Sum.inl ())) =
      Real.sqrt (S x (Sum.inl ()) (Sum.inl ())) := by
    simpa [p, scalarSchurPivot] using hsqrt
  have hsqrt_sq' : (Real.sqrt (S x (Sum.inl ()) (Sum.inl ()))) ^ 2 =
      S x (Sum.inl ()) (Sum.inl ()) := by
    simpa [p, scalarSchurPivot] using hsqrt_sq
  have hsymm (i : ι) :
      S x (Sum.inr i) (Sum.inl ()) =
        S x (Sum.inl ()) (Sum.inr i) := by
    have h := hS.apply (Sum.inr i) (Sum.inl ())
    simpa only [starRingEnd_apply, star_id_of_comm] using h.symm
  let b : ℝ := ∑ i : ι, S x (Sum.inl ()) (Sum.inr i) * u i
  let dval : ℝ := ∑ i : ι, u i *
    ∑ j : ι, S x (Sum.inr i) (Sum.inr j) * u j
  have hfull :
      dotProduct (Sum.elim (fun _ : Unit ↦ v) u)
          ((S x).mulVec (Sum.elim (fun _ : Unit ↦ v) u)) =
        p * v ^ 2 + 2 * v * b + dval := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_unique]
    rw [show (default : Unit) = () from rfl]
    simp_rw [hsymm]
    change v * (p * v + b) +
        ∑ i : ι, u i *
          (S x (Sum.inl ()) (Sum.inr i) * v +
            ∑ j : ι, S x (Sum.inr i) (Sum.inr j) * u j) =
      p * v ^ 2 + 2 * v * b + dval
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hcross :
        (∑ i : ι, u i * (S x (Sum.inl ()) (Sum.inr i) * v)) = v * b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [hcross]
    dsimp [dval]
    ring
  have hrowSum :
      (∑ i : ι,
        (S x (Sum.inl ()) (Sum.inr i) * p⁻¹) * Real.sqrt p * u i) =
        p⁻¹ * Real.sqrt p * b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hrow :
      dotProduct (scalarSchurFactorRow a S x)
          (Sum.elim (fun _ : Unit ↦ v) u) =
        Real.sqrt p * (v + p⁻¹ * b) := by
    simp only [dotProduct, Fintype.sum_sum_type, scalarSchurFactorRow,
      Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
    change safeSqrt a p * v +
        ∑ i : ι, (S x (Sum.inl ()) (Sum.inr i) *
          safeReciprocal a p) * safeSqrt a p * u i = _
    rw [hinv, hsqrt, hrowSum]
    ring
  have hcorrection :
      (∑ i : ι, u i *
        ∑ j : ι,
          (S x (Sum.inl ()) (Sum.inr i) * p⁻¹ *
            S x (Sum.inl ()) (Sum.inr j)) * u j) =
        p⁻¹ * b ^ 2 := by
    have hinner (i : ι) :
        (∑ j : ι,
          (S x (Sum.inl ()) (Sum.inr i) * p⁻¹ *
            S x (Sum.inl ()) (Sum.inr j)) * u j) =
          S x (Sum.inl ()) (Sum.inr i) * p⁻¹ * b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    simp_rw [hinner]
    have hsum :
        (∑ i : ι, u i * (S x (Sum.inl ()) (Sum.inr i) * p⁻¹)) =
          p⁻¹ * b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    calc
      (∑ i : ι, u i *
          (S x (Sum.inl ()) (Sum.inr i) * p⁻¹ * b)) =
          (∑ i : ι,
            u i * (S x (Sum.inl ()) (Sum.inr i) * p⁻¹)) * b := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = p⁻¹ * b ^ 2 := by rw [hsum]; ring
  have hschur :
      dotProduct u ((scalarSchurComplement a S x).mulVec u) =
        dval - p⁻¹ * b ^ 2 := by
    simp only [dotProduct, mulVec, scalarSchurComplement]
    change (∑ i : ι, u i *
      ∑ j : ι,
        (S x (Sum.inr i) (Sum.inr j) -
          (S x (Sum.inr i) (Sum.inl ()) *
            safeReciprocal a p) *
              S x (Sum.inl ()) (Sum.inr j)) * u j) = _
    rw [hinv]
    simp_rw [hsymm, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [Finset.sum_sub_distrib, hcorrection]
  rw [hfull, hrow, hschur]
  field_simp [ne_of_gt hp]
  nlinarith [hsqrt_sq]

end OptimalConvergenceRates.AverageCase.UpperBounds
