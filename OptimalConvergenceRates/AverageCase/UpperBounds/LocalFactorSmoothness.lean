import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventExactFactors

/-!
# Global smoothness of local quadratic factors

The safe scalar Schur operations make every recursively extracted row globally smooth.  This
module records that structural fact and propagates it through whitening and the safe inverse
chart to the intrinsic ambient local factors.
-/

open Finset Matrix
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem scalarSchurComplement_entry_contDiff
    {q : ℕ} {a : ℝ} (ha : 0 < a)
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (hentries : ∀ i j, ContDiff ℝ q (fun x ↦ S x i j)) (i j : ι) :
    ContDiff ℝ q (fun x ↦ scalarSchurComplement a S x i j) := by
  unfold scalarSchurComplement scalarSchurPivot
  exact (hentries (Sum.inr i) (Sum.inr j)).sub
    (((hentries (Sum.inr i) (Sum.inl ())).mul
      ((safeReciprocal_contDiff ha q).comp
        (hentries (Sum.inl ()) (Sum.inl ())))).mul
      (hentries (Sum.inl ()) (Sum.inr j)))

theorem scalarSchurFactorRow_entry_contDiff
    {q : ℕ} {a : ℝ} (ha : 0 < a)
    {S : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (hentries : ∀ i j, ContDiff ℝ q (fun x ↦ S x i j))
    (i : Unit ⊕ ι) :
    ContDiff ℝ q (fun x ↦ scalarSchurFactorRow a S x i) := by
  cases i with
  | inl u =>
      rcases u with ⟨⟩
      unfold scalarSchurFactorRow scalarSchurPivot
      exact (safeSqrt_contDiff ha q).comp (hentries (Sum.inl ()) (Sum.inl ()))
  | inr j =>
      unfold scalarSchurFactorRow scalarSchurPivot
      exact ((hentries (Sum.inl ()) (Sum.inr j)).mul
        ((safeReciprocal_contDiff ha q).comp
          (hentries (Sum.inl ()) (Sum.inl ())))).mul
        ((safeSqrt_contDiff ha q).comp
          (hentries (Sum.inl ()) (Sum.inl ())))

theorem scalarTriangularRows_entry_contDiff
    (d q : ℕ) {a : ℝ} (ha : 0 < a)
    (S : E → Matrix (Fin d) (Fin d) ℝ)
    (hentries : ∀ i j, ContDiff ℝ q (fun x ↦ S x i j))
    (r i : Fin d) :
    ContDiff ℝ q (fun x ↦ scalarTriangularRows d a S r x i) := by
  induction d with
  | zero => exact Fin.elim0 r
  | succ n ih =>
      let e := finSuccBlockEquiv n
      let B := scalarFinBlock n S
      let C := scalarSchurComplement a B
      have hBentries (j k : Unit ⊕ Fin n) :
          ContDiff ℝ q (fun x ↦ B x j k) := by
        simpa [B, scalarFinBlock, Matrix.reindex_apply] using
          hentries (e.symm j) (e.symm k)
      have hCentries (j k : Fin n) : ContDiff ℝ q (fun x ↦ C x j k) := by
        simpa [C] using scalarSchurComplement_entry_contDiff ha hBentries j k
      refine Fin.cases ?_ (fun rtail ↦ ?_) r
      · simpa [scalarTriangularRows, B] using
          scalarSchurFactorRow_entry_contDiff ha hBentries (e i)
      · refine Fin.cases ?_ (fun itail ↦ ?_) i
        · simpa [scalarTriangularRows] using (contDiff_const : ContDiff ℝ q (fun _ : E ↦ (0 : ℝ)))
        · simpa [scalarTriangularRows, C] using ih C hCentries rtail itail

theorem chartSchurRows_entry_contDiff {d D q : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u : Fin d → ℝ) (r i : Fin d) :
    ContDiff ℝ q (fun z ↦ chartSchurRows sign G u r z i) := by
  unfold chartSchurRows
  exact scalarTriangularRows_entry_contDiff d q (by norm_num) _
    (fun j k ↦ contDiff_chartWhitenedTaylorMatrix_entry_order sign G u j k q) r i

theorem spectralWhitenedCoordinate_contDiff {d q : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ContDiff ℝ q (fun z ↦ spectralWhitenedCoordinates H z i) := by
  rw [show (fun z ↦ spectralWhitenedCoordinates H z i) =
      fun z ↦ ∑ j : Fin d, (Real.sqrt 2)⁻¹ * positiveSqrtMatrix H i j * z j by
    funext z
    simp only [spectralWhitenedCoordinates, Pi.smul_apply, mulVec, smul_eq_mul]
    change (Real.sqrt 2)⁻¹ * (∑ j : Fin d, positiveSqrtMatrix H i j * z j) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring]
  apply ContDiff.sum
  intro j _hj
  fun_prop

theorem chartLocalQuadraticFactor_contDiff {d D q : ℕ}
    (sign : ℝ) (G : Form (d + 1) D) (u : Fin d → ℝ) (r : Fin d) :
    ContDiff ℝ q (chartLocalQuadraticFactor sign G u r) := by
  unfold chartLocalQuadraticFactor dotProduct
  apply ContDiff.sum
  intro i _hi
  exact (chartSchurRows_entry_contDiff sign G u r i).mul
    (spectralWhitenedCoordinate_contDiff (chartHessianMatrix sign G u) i)

theorem sphereLocalQuadraticFactor_contDiff {d D q : ℕ}
    (G : Form (d + 1) D) (p : SphereLocalMinimum G) (r : Fin d) :
    ContDiff ℝ q (sphereLocalQuadraticFactor G p r) := by
  unfold sphereLocalQuadraticFactor
  exact (chartLocalQuadraticFactor_contDiff
      (preferredChartSign p.1) G (preferredChartCoordinate p.1) r).comp
    ((safeStereographicInverse_contDiff (preferredChartSign p.1) q).sub contDiff_const)

end OptimalConvergenceRates.AverageCase.UpperBounds
