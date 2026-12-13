import OptimalConvergenceRates.AverageCase.LowerBounds.FixedOrderRepair
/-!
Real-valued sphere SOS errors are uniformly nonnegative, dominated, and stable in the
ordinary monomial coefficients once the hierarchy order is above the repair order.
-/

open MvPolynomial Finset MeasureTheory
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open QuarticConvergence SphereBallTransfers

/-- The exact hypothesis supplied by `fixedOrderRepair_spec`, separated out so the analytic
consequences can be reused without choosing its witnesses globally. -/
def IsFixedOrderRepair (k₀ : ℕ) (K : ℝ) : Prop :=
  2 ≤ k₀ ∧ 1 ≤ K ∧
    ∀ (p : MvPolynomial (Fin 5) ℝ) (A : ℝ),
      p.totalDegree ≤ 4 → 0 ≤ A →
      (∀ x, x ∈ sphereSet 5 → |MvPolynomial.eval x p| ≤ A) →
      SphereSOSMod (p + MvPolynomial.C (K * A)) k₀

theorem exists_fixedOrderRepair :
    ∃ (k₀ : ℕ) (K : ℝ), IsFixedOrderRepair k₀ K := by
  simpa [IsFixedOrderRepair] using fixedOrderRepair_spec

/-- Coefficient distance is bounded by dimension times the ambient sup norm. -/
theorem QuarticForm5.coeffDist_le_card_mul_norm (G H : QuarticForm5) :
    G.coeffDist H ≤ Fintype.card QuarticMonomialIndex * ‖G - H‖ := by
  simpa [Kostlan.Form.coeffDist, Real.norm_eq_abs, Pi.sub_apply, nsmul_eq_mul] using
    (Pi.sum_norm_apply_le_norm (G - H))

/-- The sphere minimum is 1-Lipschitz for coefficient ℓ¹ distance. -/
theorem abs_spherePolyMin_sub_le_coeffDist (G H : QuarticForm5) :
    |spherePolyMin G.toMvPolynomial - spherePolyMin H.toMvPolynomial| ≤ G.coeffDist H := by
  obtain ⟨xG, hxG, hG⟩ := spherePolyMin_mem (by omega : 0 < 5) G.toMvPolynomial
  obtain ⟨xH, hxH, hH⟩ := spherePolyMin_mem (by omega : 0 < 5) H.toMvPolynomial
  rw [abs_le]
  constructor
  · have hmin := spherePolyMin_le_eval H.toMvPolynomial xG hxG
    have heval := G.abs_eval_sub_le_coeffDist H xG hxG
    rw [hG] at heval
    linarith [neg_le_of_abs_le heval]
  · have hmin := spherePolyMin_le_eval G.toMvPolynomial xH hxH
    have heval := G.abs_eval_sub_le_coeffDist H xH hxH
    rw [hH] at heval
    linarith [le_of_abs_le heval]

/-- The repair certificate for the difference of two coefficient vectors, promoted to every
larger hierarchy order. -/
theorem difference_repair {k₀ : ℕ} {K : ℝ} (hrepair : IsFixedOrderRepair k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) (G H : QuarticForm5) :
    SphereSOSMod
      (H.toMvPolynomial - G.toMvPolynomial + MvPolynomial.C (K * G.coeffDist H)) s := by
  have hdegree : (H.toMvPolynomial - G.toMvPolynomial).totalDegree ≤ 4 := by
    exact (MvPolynomial.totalDegree_sub _ _).trans <|
      max_le H.toMvPolynomial_totalDegree_le G.toMvPolynomial_totalDegree_le
  have heval (x : Fin 5 → ℝ) (hx : x ∈ sphereSet 5) :
      |MvPolynomial.eval x (H.toMvPolynomial - G.toMvPolynomial)| ≤ G.coeffDist H := by
    simp only [map_sub]
    rw [abs_sub_comm]
    exact G.abs_eval_sub_le_coeffDist H x hx
  exact (hrepair.2.2 _ (G.coeffDist H) hdegree (G.coeffDist_nonneg H) heval).mono hs

/-- Above the repair order, every quartic coefficient vector has a nonempty feasible set. -/
theorem sphereSOSFeasible_nonempty_of_repair {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) (G : QuarticForm5) :
    (sphereSOSFeasible G.toMvPolynomial s).Nonempty := by
  have hcert := hrepair.2.2 G.toMvPolynomial G.coeffL1
    G.toMvPolynomial_totalDegree_le G.coeffL1_nonneg
    G.abs_eval_toMvPolynomial_le_coeffL1
  refine ⟨-(K * G.coeffL1), ?_⟩
  change SphereSOSMod
    (G.toMvPolynomial - MvPolynomial.C (-(K * G.coeffL1))) s
  have hsos := hcert.mono hs
  convert hsos using 1
  simp only [map_neg]
  ring

/-- A feasible lower value for one coefficient vector shifts to a feasible lower value for
another, with loss `K * coeffDist`. -/
theorem sphereSOSFeasible_shift {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G H : QuarticForm5) {l : ℝ} (hl : l ∈ sphereSOSFeasible G.toMvPolynomial s) :
    l - K * G.coeffDist H ∈ sphereSOSFeasible H.toMvPolynomial s := by
  have hdiff := difference_repair hrepair hs G H
  have hadd := hl.add hdiff
  change SphereSOSMod
    (H.toMvPolynomial - MvPolynomial.C (l - K * G.coeffDist H)) s
  convert hadd using 1
  simp only [map_sub]
  ring

/-- The real feasible-set supremum is `K`-Lipschitz for coefficient ℓ¹ distance. -/
theorem abs_sSup_sphereSOSFeasible_sub_le {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G H : QuarticForm5) :
    |sSup (sphereSOSFeasible G.toMvPolynomial s) -
        sSup (sphereSOSFeasible H.toMvPolynomial s)| ≤ K * G.coeffDist H := by
  have hGne := sphereSOSFeasible_nonempty_of_repair hrepair hs G
  have hHne := sphereSOSFeasible_nonempty_of_repair hrepair hs H
  have hGbdd := sphereSOSFeasible_bddAbove (sphereSet_nonempty (by omega))
    G.toMvPolynomial s
  have hHbdd := sphereSOSFeasible_bddAbove (sphereSet_nonempty (by omega))
    H.toMvPolynomial s
  have hGH : sSup (sphereSOSFeasible G.toMvPolynomial s) ≤
      sSup (sphereSOSFeasible H.toMvPolynomial s) + K * G.coeffDist H := by
    apply csSup_le hGne
    intro l hl
    have hle := le_csSup hHbdd (sphereSOSFeasible_shift hrepair hs G H hl)
    linarith
  have hdist : H.coeffDist G = G.coeffDist H := by
    simp [Kostlan.Form.coeffDist, abs_sub_comm]
  have hHG : sSup (sphereSOSFeasible H.toMvPolynomial s) ≤
      sSup (sphereSOSFeasible G.toMvPolynomial s) + K * G.coeffDist H := by
    apply csSup_le hHne
    intro l hl
    have hshift := sphereSOSFeasible_shift hrepair hs H G hl
    rw [hdist] at hshift
    have hle := le_csSup hGbdd hshift
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Above the repair order, the real sphere SOS error is nonnegative. -/
theorem sphereSOSError_nonneg_of_repair {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) (G : QuarticForm5) :
    0 ≤ sphereSOSError G.toMvPolynomial s := by
  rw [sphereSOSError, sub_nonneg]
  exact csSup_le (sphereSOSFeasible_nonempty_of_repair hrepair hs G) fun l hl ↦
    sphereSOSFeasible_le_spherePolyMin (sphereSet_nonempty (by omega)) _ _ hl

/-- The error is dominated by `(K+1)` times coefficient ℓ¹. -/
theorem sphereSOSError_le_coeffL1 {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) (G : QuarticForm5) :
    sphereSOSError G.toMvPolynomial s ≤ (K + 1) * G.coeffL1 := by
  obtain ⟨xmin, hxmin, hmin⟩ := spherePolyMin_mem (by omega : 0 < 5) G.toMvPolynomial
  have hminUpper : spherePolyMin G.toMvPolynomial ≤ G.coeffL1 := by
    rw [← hmin]
    exact (le_abs_self _).trans (G.abs_eval_toMvPolynomial_le_coeffL1 xmin hxmin)
  have hfeas : -(K * G.coeffL1) ∈ sphereSOSFeasible G.toMvPolynomial s := by
    have hcert := hrepair.2.2 G.toMvPolynomial G.coeffL1
      G.toMvPolynomial_totalDegree_le G.coeffL1_nonneg
      G.abs_eval_toMvPolynomial_le_coeffL1
    change SphereSOSMod
      (G.toMvPolynomial - MvPolynomial.C (-(K * G.coeffL1))) s
    have hsos := hcert.mono hs
    convert hsos using 1
    simp only [map_neg]
    ring
  have hsup := le_csSup
    (sphereSOSFeasible_bddAbove (sphereSet_nonempty (by omega)) G.toMvPolynomial s) hfeas
  rw [sphereSOSError]
  linarith

/-- Uniform coefficient stability of the real-valued hierarchy error. -/
theorem abs_sphereSOSError_sub_le {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G H : QuarticForm5) :
    |sphereSOSError G.toMvPolynomial s - sphereSOSError H.toMvPolynomial s| ≤
      (K + 1) * G.coeffDist H := by
  have hmin := abs_spherePolyMin_sub_le_coeffDist G H
  have hsup := abs_sSup_sphereSOSFeasible_sub_le hrepair hs G H
  rw [sphereSOSError, sphereSOSError]
  calc
    |(spherePolyMin G.toMvPolynomial - sSup (sphereSOSFeasible G.toMvPolynomial s)) -
        (spherePolyMin H.toMvPolynomial - sSup (sphereSOSFeasible H.toMvPolynomial s))| =
        |(spherePolyMin G.toMvPolynomial - spherePolyMin H.toMvPolynomial) -
          (sSup (sphereSOSFeasible G.toMvPolynomial s) -
            sSup (sphereSOSFeasible H.toMvPolynomial s))| := by
              congr 1 <;> ring
    _ ≤ |spherePolyMin G.toMvPolynomial - spherePolyMin H.toMvPolynomial| +
          |sSup (sphereSOSFeasible G.toMvPolynomial s) -
            sSup (sphereSOSFeasible H.toMvPolynomial s)| := abs_sub _ _
    _ ≤ G.coeffDist H + K * G.coeffDist H := add_le_add hmin hsup
    _ = (K + 1) * G.coeffDist H := by ring

/-- The hierarchy error is continuous as a function of the finite coefficient vector. -/
theorem continuous_sphereSOSError {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    Continuous (fun G : QuarticForm5 ↦ sphereSOSError G.toMvPolynomial s) := by
  have hK : 0 ≤ K + 1 := by linarith [hrepair.2.1]
  let C : NNReal := ⟨(K + 1) * Fintype.card QuarticMonomialIndex,
    mul_nonneg hK (Nat.cast_nonneg _)⟩
  apply LipschitzWith.continuous (K := C)
  rw [lipschitzWith_iff_dist_le_mul]
  intro G H
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |sphereSOSError G.toMvPolynomial s - sphereSOSError H.toMvPolynomial s| ≤
        (K + 1) * G.coeffDist H := abs_sphereSOSError_sub_le hrepair hs G H
    _ ≤ (K + 1) * (Fintype.card QuarticMonomialIndex * ‖G - H‖) :=
      mul_le_mul_of_nonneg_left (G.coeffDist_le_card_mul_norm H) (by linarith [hrepair.2.1])
    _ = ((K + 1) * (Fintype.card QuarticMonomialIndex : ℝ)) * ‖G - H‖ := by ring
    _ = (C : ℝ) * ‖G - H‖ := by
      rfl

end AverageCase
end OptimalConvergenceRates

end
