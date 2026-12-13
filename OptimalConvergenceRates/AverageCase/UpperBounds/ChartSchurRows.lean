import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventWhitenedJets

/-!
# Smooth scalar Schur rows for the whitened Taylor matrix

On the fixed spectral interval `[3/4, 5/4]`, recursive scalar square completion gives
an exact triangular sum-of-squares factorization.  The globally smooth safe scalar
operations make every row coefficient inherit the whitened entry jet scale.
-/

open Finset Matrix Set
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- Recursive normalized Schur rows for a chart Taylor-matrix family. -/
def chartSchurRows {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) : Fin d → (Fin d → ℝ) → Fin d → ℝ :=
  scalarTriangularRows d (3 / 8 : ℝ)
    (chartWhitenedTaylorMatrix sign G u)

/-- Deterministic jet budget for all normalized Schur-row coefficients. -/
def chartSchurJetBudget (d q : ℕ) (M : ℝ) : ℝ :=
  scalarTriangularJetBudget d q (3 / 8 : ℝ) (5 / 4 : ℝ) M (by norm_num)

theorem chartSchurJetBudget_nonneg (d q : ℕ) (M : ℝ) :
    0 ≤ chartSchurJetBudget d q M := by
  exact scalarTriangularJetBudget_nonneg d q (3 / 8 : ℝ) (5 / 4 : ℝ) M
    (by norm_num)

theorem chartSchurRows_exact
    {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z v : Fin d → ℝ)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z)) :
    dotProduct v ((chartWhitenedTaylorMatrix sign G u z).mulVec v) =
      ∑ r : Fin d, (dotProduct (chartSchurRows sign G u r z) v) ^ 2 := by
  simpa [chartSchurRows] using
    scalarTriangularRows_exact d (by norm_num : (0 : ℝ) < 3 / 8)
      (by norm_num : (2 : ℝ) * (3 / 8) ≤ 3 / 4)
      (chartWhitenedTaylorMatrix sign G u) z hquad v

theorem chartSchurRows_entry_hasScaledJetBoundAt
    {d D q : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) {t M : ℝ}
    (hentries : ∀ i j : Fin d,
      HasScaledJetBoundAt q t M
        (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) z)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z))
    (r i : Fin d) :
    HasScaledJetBoundAt q t (chartSchurJetBudget d q M)
      (fun w : Fin d → ℝ ↦ chartSchurRows sign G u r w i) z := by
  simpa [chartSchurRows, chartSchurJetBudget] using
    scalarTriangularRows_entry_hasScaledJetBoundAt d q
      (by norm_num : (0 : ℝ) < 3 / 8)
      (by norm_num : (2 : ℝ) * (3 / 8) ≤ 3 / 4)
      (chartWhitenedTaylorMatrix sign G u) z hentries hquad r i

end OptimalConvergenceRates.AverageCase.UpperBounds
