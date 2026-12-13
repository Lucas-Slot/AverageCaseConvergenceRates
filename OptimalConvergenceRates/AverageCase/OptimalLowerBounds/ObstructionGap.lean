import OptimalConvergenceRates.AverageCase.OptimalBoundsCommon
import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RescaledFamily

/-! Passage from the polynomial root obstruction to the real hierarchy gap. -/

noncomputable section

open MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open QuarticConvergence SphereBallTransfers Kostlan

/-- All feasible values are negative if even the unshifted objective has no
bounded-degree square representation on the sphere. -/
theorem spherePolyMin_le_error_of_no_roots {n s : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hf : (sphereSOSFeasible p s).Nonempty)
    (hno : ∀ (m : ℕ) (q : Fin m → MvPolynomial (Fin n) ℝ), (∀ i, (q i).totalDegree ≤ s) →
      ¬ ∀ x ∈ sphereSet n, eval x p = ∑ i, eval x (q i)^2) :
    spherePolyMin p ≤ sphereSOSError p s := by
  have he : sSup (sphereSOSFeasible p s) ≤ 0 := by
    apply csSup_le hf
    intro l hl
    change SphereSOSMod (p - C l) s at hl
    by_contra! hpos
    have hc : SphereSOSMod p s := by
      simpa using hl.add (sphereSOSMod_const hpos.le)
    obtain ⟨m, q, v, hp, hq⟩ := hc
    apply hno m q hq
    intro x hx
    simpa [eval_sphereRelation_of_mem hx] using congrArg (eval x) hp
  unfold sphereSOSError
  linarith

/-- The gap lower bound from a robust polynomial obstruction, uniformly above
the single order where every objective of this degree is feasible. -/
theorem rescaledFamily_gap_of_no_roots {h d : ℕ} (hd : 2 ≤ d) :
    ∃ j : ℕ, ∀ s ≥ j, ∀ (c r ε : ℝ), 0 < c → 0 ≤ r → r ≤ 1 → ε ≤ min c 1 / 6 →
      ∀ A : MvPolynomial (Fin (4+h)) ℝ, A.IsHomogeneous (2*d) →
      (∀ x ∈ sphereSet (4+h), |eval x A| ≤ ε * perturbationWeight r x) →
      (∀ (m : ℕ) (q : Fin m → MvPolynomial (Fin (4+h)) ℝ),
        (∀ i, (q i).totalDegree ≤ s) → ¬ ∀ x ∈ sphereSet (4+h),
        eval x (rescaledFamily h d c r + A) = ∑ i, eval x (q i)^2) →
      min c 1 / 6 * r^4 ≤ sphereSOSError (rescaledFamily h d c r + A) s := by
  obtain ⟨j, K, hj⟩ := GapRegularity.exists_fixedDegreeRepair (n := 4+h) (D := 2*d) (by omega)
  refine ⟨j, ?_⟩
  intro s hs c r ε hc hr hr' hε A hA hpert hno
  let p := rescaledFamily h d c r + A
  have hp : p.IsHomogeneous (2*d) := (rescaledFamily_isHomogeneous h hd c r).add hA
  have hf := GapRegularity.sphereSOSFeasible_nonempty_of_repair hj hs (Form.ofPolynomial (2*d) p)
  rw [Form.toMvPolynomial_ofPolynomial hp] at hf
  obtain ⟨x, hx, hmin⟩ := spherePolyMin_mem (by omega : 0 < 4+h) p
  apply le_trans _ (spherePolyMin_le_error_of_no_roots p hf hno)
  rw [← hmin]
  have hW : r^4 ≤ perturbationWeight r x := by
    dsimp [perturbationWeight, normalSq]
    linarith [sq_nonneg (softSq x), Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (x (Fin.natAdd 4 i)))]
  have hW0 := (by positivity : 0 ≤ r^4).trans hW
  have he := rescaledFamily_coercive h d hc hr hr' x hx
  have ha := (neg_le_abs (eval x A)).trans (hpert x hx)
  change _ ≤ eval x (rescaledFamily h d c r + A)
  rw [map_add]
  nlinarith [mul_le_mul_of_nonneg_right hε hW0,
    mul_le_mul_of_nonneg_left hW (le_min hc.le (by norm_num : (0:ℝ) ≤ 1))]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
