import OptimalConvergenceRates.AverageCase.UpperBounds.WhitenedCoordinatesJets

/-!
# Exact local square factors in a sphere chart

The normalized Schur rows are paired with the fixed whitened coordinate map.  Their
squares exactly equal the Taylor increment around a spherical local minimum, and the
factor jets remain controlled at the curvature scale.
-/

open Finset Matrix Set
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem hasScaledJetBoundAt_finset_sum
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t : ℝ} {s : Finset ι} {M : ι → ℝ}
    {f : ι → E → ℝ} {x : E}
    (ht : 0 < t)
    (hf : ∀ i ∈ s, HasScaledJetBoundAt q t (M i) (f i) x) :
    HasScaledJetBoundAt q t (∑ i ∈ s, M i)
      (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using
        (hasScaledJetBoundAt_const (q := q) (x := x) ht
          (by simp : (0 : ℝ) ≤ 0) (by simp : ‖(0 : ℝ)‖ ≤ 0))
  | @insert a s ha ih =>
      have haJet := hf a (Finset.mem_insert_self a s)
      have hsJet := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using haJet.add hsJet

/-- The actual local factor obtained by applying one normalized Schur row to the
whitened displacement coordinate. -/
def chartLocalQuadraticFactor {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u : Fin d → ℝ)
    (r : Fin d) (z : Fin d → ℝ) : ℝ :=
  dotProduct (chartSchurRows sign G u r z)
    (spectralWhitenedCoordinates (chartHessianMatrix sign G u) z)

theorem chartLocalQuadraticFactor_exact
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (G : Form (d + 1) D) (u z : Fin d → ℝ)
    (hu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hH : (chartHessianMatrix sign G u).PosDef)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z)) :
    chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      ∑ r : Fin d, (chartLocalQuadraticFactor sign G u r z) ^ 2 := by
  rw [chartEvaluation_sub_eq_dot_chartTaylorMatrix_of_localMinimizer
    hsign G u z hu]
  have hwhite := spectrallyWhitenedMatrix_exact hH
    (chartTaylorMatrix sign G u z) z
  have hschur := chartSchurRows_exact sign G u z
    (spectralWhitenedCoordinates (chartHessianMatrix sign G u) z) hquad
  unfold chartLocalQuadraticFactor
  rw [← hschur]
  change dot ((chartTaylorMatrix sign G u z).mulVec z) z =
    dotProduct (spectralWhitenedCoordinates (chartHessianMatrix sign G u) z)
      ((spectrallyWhitenedMatrix (chartHessianMatrix sign G u)
        (chartTaylorMatrix sign G u z)).mulVec
          (spectralWhitenedCoordinates (chartHessianMatrix sign G u) z))
  rw [hwhite]
  unfold dot dotProduct
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem chartLocalQuadraticFactor_hasScaledJetBoundAt
    {d D q : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) {t M K : ℝ}
    (hentries : ∀ i j : Fin d,
      HasScaledJetBoundAt q t M
        (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) z)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z))
    (hH : (chartHessianMatrix sign G u).PosDef)
    (hK : 0 ≤ K)
    (hdiag : ∀ j : Fin d, chartHessianMatrix sign G u j j ≤ K)
    (ht1 : t ≤ 1) (hz : ‖z‖ ≤ 1) (r : Fin d) :
    HasScaledJetBoundAt q t
      ((d : ℝ) * ((2 : ℝ) ^ q * chartSchurJetBudget d q M *
        ((d : ℝ) * max 1 K)))
      (chartLocalQuadraticFactor sign G u r) z := by
  have ht : 0 < t := (hentries r r).2.1
  have hterm (i : Fin d) :
      HasScaledJetBoundAt q t
        ((2 : ℝ) ^ q * chartSchurJetBudget d q M *
          ((d : ℝ) * max 1 K))
        (fun w : Fin d → ℝ ↦
          chartSchurRows sign G u r w i *
            spectralWhitenedCoordinates (chartHessianMatrix sign G u) w i) z := by
    exact (chartSchurRows_entry_hasScaledJetBoundAt
      sign G u z hentries hquad r i).mul
        (spectralWhitenedCoordinate_hasScaledJetBoundAt
          hH hK hdiag ht ht1 z hz i)
  have hsum := hasScaledJetBoundAt_finset_sum
    (q := q) (x := z) ht (s := Finset.univ)
      (M := fun _ : Fin d ↦
        (2 : ℝ) ^ q * chartSchurJetBudget d q M *
          ((d : ℝ) * max 1 K))
      (f := fun i w ↦ chartSchurRows sign G u r w i *
        spectralWhitenedCoordinates (chartHessianMatrix sign G u) w i)
      (fun i _hi ↦ hterm i)
  change HasScaledJetBoundAt q t
    ((d : ℝ) * ((2 : ℝ) ^ q * chartSchurJetBudget d q M *
      ((d : ℝ) * max 1 K)))
    (fun w : Fin d → ℝ ↦ ∑ i : Fin d,
      chartSchurRows sign G u r w i *
        spectralWhitenedCoordinates (chartHessianMatrix sign G u) w i) z
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

end OptimalConvergenceRates.AverageCase.UpperBounds
