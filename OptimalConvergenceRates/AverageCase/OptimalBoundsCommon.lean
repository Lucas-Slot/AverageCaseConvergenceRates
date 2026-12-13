import OptimalConvergenceRates.AverageCase.SphereGapRegularity

/-! Degree conventions and expectations for the sharp Kostlan sphere bounds. -/

noncomputable section

open MeasureTheory MvPolynomial
open scoped ProbabilityTheory

namespace OptimalConvergenceRates.AverageCase.OptimalBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Certificate with the manuscript's full degree budget, including the ideal term. -/
def FullDegreeCertificate {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → MvPolynomial (Fin n) ℝ) (v : MvPolynomial (Fin n) ℝ),
    p = (∑ i, q i ^ 2) + sphereRelation n * v ∧
    (∀ i, 2 * (q i).totalDegree ≤ k) ∧ (sphereRelation n * v).totalDegree ≤ k

theorem fullDegreeCertificate_iff {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ k) :
    FullDegreeCertificate p k ↔ SphereSOSMod p (k / 2) := by
  constructor
  · rintro ⟨m, q, v, eqn, hq, -⟩
    exact ⟨m, q, v, eqn, fun i ↦ by have := hq i; omega⟩
  · rintro ⟨m, q, v, eqn, hq⟩
    have hdeg (i) : 2 * (q i).totalDegree ≤ k := by have := hq i; omega
    refine ⟨m, q, v, eqn, hdeg, ?_⟩
    have hv : sphereRelation n * v = p - ∑ i, q i ^ 2 := by rw [eqn]; abel
    rw [hv]
    apply (totalDegree_sub ..).trans (max_le hp ?_)
    exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_pow _ 2).trans (hdeg i)

/-- The two order conventions select exactly the same feasible values, even at odd orders. -/
theorem fullDegreeFeasible_eq {n k : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ k) :
    {l : ℝ | FullDegreeCertificate (p - C l) k} = sphereSOSFeasible p (k / 2) := by
  ext l
  exact fullDegreeCertificate_iff ((totalDegree_sub_C_le p l).trans hp)

def rawMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s]

def normalizedMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s]

/-- Every realization has the deterministic quartic bound with a common constant. -/
theorem eventual_quartic_bound {n D : ℕ} (hn : 3 ≤ n) :
    ∃ (B : ℝ) (s₀ : ℕ), 0 < B ∧ 0 < s₀ ∧ ∀ s ≥ s₀, ∀ G : Form n D,
      0 ≤ sphereSOSError G.toMvPolynomial s ∧
      sphereSOSError G.toMvPolynomial s ≤ B * G.bwNorm / (s : ℝ) ^ 4 := by
  obtain ⟨C₀, s₀, hC, hs₀, cert⟩ := quarticSphereFixedDegreeCertificate (d := D) hn
  obtain ⟨j, K, hj⟩ := GapRegularity.exists_fixedDegreeRepair (D := D) hn
  refine ⟨C₀ * (2 * Form.coefficientRadiusBound n D), max s₀ j, ?_,
    hs₀.trans_le (le_max_left ..), ?_⟩
  · exact mul_pos hC (mul_pos (by norm_num) (Form.coefficientRadiusBound_pos ..))
  intro s hs G
  refine ⟨GapRegularity.sphereSOSError_nonneg_of_repair (by omega) hj
    ((le_max_right ..).trans hs) G, ?_⟩
  have hc := cert G.toMvPolynomial s G.toMvPolynomial_totalDegree_le ((le_max_left ..).trans hs)
  have he := sphereSOSError_le_of_certificate _ _ (sphereSet_nonempty (by omega : 0 < n)) hc
  apply he.trans
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (G.spherePolyOscillation_toMvPolynomial_le_bwNorm (by omega)) hC.le)
    (by positivity)

/-- Above one common order, normalization separates the radius from the gap
pointwise on the full coefficient space, including its origin. -/
theorem eventual_gap_eq_radius_mul_normalized {n D : ℕ} (hn : 3 ≤ n) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ G : Form n D, sphereSOSError G.toMvPolynomial s =
      G.bwNorm * sphereSOSError G.bwNormalize.toMvPolynomial s := by
  obtain ⟨B, j, _, _, hq⟩ := eventual_quartic_bound (D := D) hn
  obtain ⟨k, K, hrepair⟩ := GapRegularity.exists_fixedDegreeRepair (D := D) hn
  refine ⟨max j k, ?_⟩
  intro s hs G
  rcases G.bwNorm_nonneg.eq_or_lt with h | h
  · have hb := hq s ((le_max_left ..).trans hs) G
    rw [← h, zero_mul]
    exact le_antisymm (by simpa [← h] using hb.2) hb.1
  · have hscale : C G.bwNorm * G.bwNormalize.toMvPolynomial = G.toMvPolynomial := by
      rw [← Form.toMvPolynomial_smul, G.bwNorm_smul_bwNormalize h]
    have hfeas := GapRegularity.sphereSOSFeasible_nonempty_of_repair hrepair
      ((le_max_right ..).trans hs)
    rw [← sphereSOSError_const_mul_of_feasible (by omega) _ h (hfeas G.bwNormalize)
      (by rw [hscale]; exact hfeas G), hscale]

end OptimalConvergenceRates.AverageCase.OptimalBounds
