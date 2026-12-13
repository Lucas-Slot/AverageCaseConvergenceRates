import OptimalConvergenceRates.AverageCase.Kostlan.Moments
import OptimalConvergenceRates.AverageCase.SphereGap
import OptimalConvergenceRates.QuarticConvergence.Sphere.FixedDegree

/-!
# Generic continuity and integrability of the sphere-SOS gap

The fixed-degree certificate supplies a repair order above which the real sphere-SOS gap is
Lipschitz in the full Kostlan coefficient vector.  Consequently both the raw gap and its
Bombieri--Weyl-normalized version are integrable under the generic Kostlan product law.
-/

open Finset MeasureTheory MvPolynomial
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace GapRegularity

open Kostlan QuarticConvergence SphereBallTransfers

/-- A fixed hierarchy order repairs every degree-`D` polynomial whose absolute value on the
sphere is bounded by `A`. -/
def IsFixedDegreeRepair (n D k₀ : ℕ) (K : ℝ) : Prop :=
  1 ≤ k₀ ∧ 1 ≤ K ∧
    ∀ (p : MvPolynomial (Fin n) ℝ) (A : ℝ),
      p.totalDegree ≤ D → 0 ≤ A →
      (∀ x, x ∈ sphereSet n → |MvPolynomial.eval x p| ≤ A) →
      SphereSOSMod (p + MvPolynomial.C (K * A)) k₀

/-- The repository's uniform fixed-degree certificate gives a generic fixed repair order. -/
theorem exists_fixedDegreeRepair {n D : ℕ} (hn : 3 ≤ n) :
    ∃ (k₀ : ℕ) (K : ℝ), IsFixedDegreeRepair n D k₀ K := by
  obtain ⟨C₀, r₀, hC₀, hr₀, hcert⟩ :=
    quarticSphereFixedDegreeCertificate (n := n) (d := D) hn
  let k₀ := max 1 r₀
  let K := 1 + 2 * C₀
  refine ⟨k₀, K, le_max_left _ _, ?_, ?_⟩
  · dsimp [K]
    nlinarith
  · intro p A hdegree hA heval
    obtain ⟨xmin, hxmin, hpmin⟩ := spherePolyMin_mem (by omega) p
    obtain ⟨xmax, hxmax, hpmax⟩ := spherePolyMax_mem (by omega) p
    have hminLower : -A ≤ spherePolyMin p := by
      have h := neg_le_of_abs_le (heval xmin hxmin)
      rwa [hpmin] at h
    have hmaxUpper : spherePolyMax p ≤ A := by
      have h := le_of_abs_le (heval xmax hxmax)
      rwa [hpmax] at h
    have hosc : spherePolyMax p - spherePolyMin p ≤ 2 * A := by linarith
    have hk₀Real : (1 : ℝ) ≤ k₀ := by exact_mod_cast le_max_left 1 r₀
    have hden : (1 : ℝ) ≤ (k₀ : ℝ) ^ 4 := one_le_pow₀ hk₀Real
    have hoscNonneg : 0 ≤ spherePolyMax p - spherePolyMin p :=
      spherePolyOscillation_nonneg (by omega) p
    have hnumNonneg : 0 ≤ C₀ * (spherePolyMax p - spherePolyMin p) :=
      mul_nonneg hC₀.le hoscNonneg
    have hdiv :
        C₀ * (spherePolyMax p - spherePolyMin p) / (k₀ : ℝ) ^ 4 ≤
          C₀ * (spherePolyMax p - spherePolyMin p) :=
      div_le_self hnumNonneg hden
    let q := -spherePolyMin p +
      C₀ * (spherePolyMax p - spherePolyMin p) / (k₀ : ℝ) ^ 4
    have hq : q ≤ K * A := by
      dsimp [q, K]
      have hmul := mul_le_mul_of_nonneg_left hosc hC₀.le
      nlinarith
    have hbase := hcert p k₀ hdegree (le_max_right 1 r₀)
    have hbase' : SphereSOSMod (p + MvPolynomial.C q) k₀ := by
      convert hbase using 1
      simp only [map_add, map_sub, map_neg, q]
      ring_nf
    have hgap : SphereSOSMod
        (MvPolynomial.C (K * A - q) : MvPolynomial (Fin n) ℝ) k₀ :=
      sphereSOSMod_const (sub_nonneg.mpr hq)
    have hadd := hbase'.add hgap
    convert hadd using 1
    simp only [map_add, map_sub, map_neg]
    ring_nf

/-- Coefficient `ℓ1` distance is bounded by dimension times the ambient function norm. -/
theorem coeffDist_le_card_mul_norm {n D : ℕ} (G H : Form n D) :
    G.coeffDist H ≤ Fintype.card (MonomialIndex n D) * ‖G - H‖ := by
  simpa [Form.coeffDist, Real.norm_eq_abs, Pi.sub_apply, nsmul_eq_mul] using
    (Pi.sum_norm_apply_le_norm (G - H))

/-- The sphere minimum is one-Lipschitz in coefficient `ℓ1` distance. -/
theorem abs_spherePolyMin_sub_le_coeffDist {n D : ℕ} (hn : 0 < n) (G H : Form n D) :
    |spherePolyMin G.toMvPolynomial - spherePolyMin H.toMvPolynomial| ≤ G.coeffDist H := by
  obtain ⟨xG, hxG, hG⟩ := spherePolyMin_mem hn G.toMvPolynomial
  obtain ⟨xH, hxH, hH⟩ := spherePolyMin_mem hn H.toMvPolynomial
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

/-- Repair the difference of two generic Kostlan coefficient vectors. -/
theorem difference_repair {n D k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedDegreeRepair n D k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G H : Form n D) :
    SphereSOSMod
      (H.toMvPolynomial - G.toMvPolynomial + MvPolynomial.C (K * G.coeffDist H)) s := by
  have hdegree : (H.toMvPolynomial - G.toMvPolynomial).totalDegree ≤ D :=
    (MvPolynomial.totalDegree_sub _ _).trans <|
      max_le H.toMvPolynomial_totalDegree_le G.toMvPolynomial_totalDegree_le
  have heval (x : Fin n → ℝ) (hx : x ∈ sphereSet n) :
      |MvPolynomial.eval x (H.toMvPolynomial - G.toMvPolynomial)| ≤ G.coeffDist H := by
    simp only [map_sub]
    rw [abs_sub_comm]
    exact G.abs_eval_sub_le_coeffDist H x hx
  exact (hrepair.2.2 _ (G.coeffDist H) hdegree (G.coeffDist_nonneg H) heval).mono hs

/-- Above the repair order every generic degree-`D` form has a feasible lower value. -/
theorem sphereSOSFeasible_nonempty_of_repair {n D k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedDegreeRepair n D k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G : Form n D) : (sphereSOSFeasible G.toMvPolynomial s).Nonempty := by
  have hcert := hrepair.2.2 G.toMvPolynomial G.coeffL1
    G.toMvPolynomial_totalDegree_le G.coeffL1_nonneg
    G.abs_eval_toMvPolynomial_le_coeffL1
  refine ⟨-(K * G.coeffL1), ?_⟩
  change SphereSOSMod (G.toMvPolynomial - MvPolynomial.C (-(K * G.coeffL1))) s
  have hsos := hcert.mono hs
  convert hsos using 1
  simp only [map_neg]
  ring

/-- Feasible values transfer between nearby coefficient vectors. -/
theorem sphereSOSFeasible_shift {n D k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedDegreeRepair n D k₀ K) {s : ℕ} (hs : k₀ ≤ s)
    (G H : Form n D) {l : ℝ} (hl : l ∈ sphereSOSFeasible G.toMvPolynomial s) :
    l - K * G.coeffDist H ∈ sphereSOSFeasible H.toMvPolynomial s := by
  have hdiff := difference_repair hrepair hs G H
  have hadd := hl.add hdiff
  change SphereSOSMod (H.toMvPolynomial - MvPolynomial.C (l - K * G.coeffDist H)) s
  convert hadd using 1
  simp only [map_sub]
  ring

/-- The real feasible-set supremum is Lipschitz in the generic coefficient vector. -/
theorem abs_sSup_sphereSOSFeasible_sub_le {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) (G H : Form n D) :
    |sSup (sphereSOSFeasible G.toMvPolynomial s) -
        sSup (sphereSOSFeasible H.toMvPolynomial s)| ≤ K * G.coeffDist H := by
  have hGne := sphereSOSFeasible_nonempty_of_repair hrepair hs G
  have hHne := sphereSOSFeasible_nonempty_of_repair hrepair hs H
  have hGbdd := sphereSOSFeasible_bddAbove (sphereSet_nonempty hn) G.toMvPolynomial s
  have hHbdd := sphereSOSFeasible_bddAbove (sphereSet_nonempty hn) H.toMvPolynomial s
  have hGH : sSup (sphereSOSFeasible G.toMvPolynomial s) ≤
      sSup (sphereSOSFeasible H.toMvPolynomial s) + K * G.coeffDist H := by
    apply csSup_le hGne
    intro l hl
    have hle := le_csSup hHbdd (sphereSOSFeasible_shift hrepair hs G H hl)
    linarith
  have hdist : H.coeffDist G = G.coeffDist H := by
    simp [Form.coeffDist, abs_sub_comm]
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

/-- Above the repair order, the generic real sphere-SOS error is nonnegative. -/
theorem sphereSOSError_nonneg_of_repair {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) (G : Form n D) :
    0 ≤ sphereSOSError G.toMvPolynomial s := by
  exact sphereSOSError_nonneg_of_feasible G.toMvPolynomial (sphereSet_nonempty hn)
    (sphereSOSFeasible_nonempty_of_repair hrepair hs G)

/-- The generic error is dominated by `(K+1)` times coefficient `ℓ1`. -/
theorem sphereSOSError_le_coeffL1 {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) (G : Form n D) :
    sphereSOSError G.toMvPolynomial s ≤ (K + 1) * G.coeffL1 := by
  obtain ⟨xmin, hxmin, hmin⟩ := spherePolyMin_mem hn G.toMvPolynomial
  have hminUpper : spherePolyMin G.toMvPolynomial ≤ G.coeffL1 := by
    rw [← hmin]
    exact (le_abs_self _).trans (G.abs_eval_toMvPolynomial_le_coeffL1 xmin hxmin)
  have hfeas : -(K * G.coeffL1) ∈ sphereSOSFeasible G.toMvPolynomial s := by
    have hcert := hrepair.2.2 G.toMvPolynomial G.coeffL1
      G.toMvPolynomial_totalDegree_le G.coeffL1_nonneg
      G.abs_eval_toMvPolynomial_le_coeffL1
    change SphereSOSMod (G.toMvPolynomial - MvPolynomial.C (-(K * G.coeffL1))) s
    have hsos := hcert.mono hs
    convert hsos using 1
    simp only [map_neg]
    ring
  have hsup := le_csSup
    (sphereSOSFeasible_bddAbove (sphereSet_nonempty hn) G.toMvPolynomial s) hfeas
  rw [sphereSOSError]
  linarith

/-- Uniform coefficient stability of the generic real hierarchy error. -/
theorem abs_sphereSOSError_sub_le {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) (G H : Form n D) :
    |sphereSOSError G.toMvPolynomial s - sphereSOSError H.toMvPolynomial s| ≤
      (K + 1) * G.coeffDist H := by
  have hmin := abs_spherePolyMin_sub_le_coeffDist hn G H
  have hsup := abs_sSup_sphereSOSFeasible_sub_le hn hrepair hs G H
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

/-- The generic hierarchy error is continuous in the finite coefficient vector. -/
theorem continuous_sphereSOSError {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) :
    Continuous (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) := by
  have hK : 0 ≤ K + 1 := by linarith [hrepair.2.1]
  let C : NNReal :=
    ⟨(K + 1) * Fintype.card (MonomialIndex n D), mul_nonneg hK (Nat.cast_nonneg _)⟩
  apply LipschitzWith.continuous (K := C)
  rw [lipschitzWith_iff_dist_le_mul]
  intro G H
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |sphereSOSError G.toMvPolynomial s - sphereSOSError H.toMvPolynomial s| ≤
        (K + 1) * G.coeffDist H := abs_sphereSOSError_sub_le hn hrepair hs G H
    _ ≤ (K + 1) * (Fintype.card (MonomialIndex n D) * ‖G - H‖) :=
      mul_le_mul_of_nonneg_left (coeffDist_le_card_mul_norm G H) hK
    _ = ((K + 1) * (Fintype.card (MonomialIndex n D) : ℝ)) * ‖G - H‖ := by ring
    _ = (C : ℝ) * ‖G - H‖ := rfl

/-- Above the repair order, the raw generic Kostlan gap is integrable. -/
theorem integrable_sphereSOSError_law {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) :
    Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) := by
  let B := Form.coefficientRadiusBound n D
  have hdom : Integrable (fun G : Form n D ↦ (K + 1) * B * G.bwNorm) (law n D) :=
    (integrable_bwNorm n D).const_mul ((K + 1) * B)
  apply hdom.mono (continuous_sphereSOSError hn hrepair hs).aestronglyMeasurable
  filter_upwards [] with G
  rw [Real.norm_eq_abs, abs_of_nonneg (sphereSOSError_nonneg_of_repair hn hrepair hs G)]
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · calc
      sphereSOSError G.toMvPolynomial s ≤ (K + 1) * G.coeffL1 :=
        sphereSOSError_le_coeffL1 hn hrepair hs G
      _ ≤ (K + 1) * (G.bwNorm * B) :=
        mul_le_mul_of_nonneg_left G.coeffL1_le_bwNorm_mul_coefficientRadiusBound
          (by linarith [hrepair.2.1])
      _ = (K + 1) * B * G.bwNorm := by ring
  · exact mul_nonneg (mul_nonneg (by linarith [hrepair.2.1])
      (Form.coefficientRadiusBound_pos n D).le) (Form.bwNorm_nonneg G)

/-- Above the repair order, the normalized generic Kostlan gap is integrable. -/
theorem integrable_sphereSOSError_bwNormalize {n D k₀ : ℕ} {K : ℝ}
    (hn : 0 < n) (hrepair : IsFixedDegreeRepair n D k₀ K)
    {s : ℕ} (hs : k₀ ≤ s) :
    Integrable
      (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) := by
  let B := Form.coefficientRadiusBound n D
  have hmeas : AEStronglyMeasurable
      (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) :=
    ((continuous_sphereSOSError hn hrepair hs).measurable.comp
      Form.measurable_bwNormalize).aestronglyMeasurable
  have hconst : Integrable (fun _G : Form n D ↦ (K + 1) * B) (law n D) :=
    integrable_const _
  apply hconst.mono hmeas
  filter_upwards [] with G
  rw [Real.norm_eq_abs, abs_of_nonneg
    (sphereSOSError_nonneg_of_repair hn hrepair hs G.bwNormalize)]
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · calc
      sphereSOSError G.bwNormalize.toMvPolynomial s ≤ (K + 1) * G.bwNormalize.coeffL1 :=
        sphereSOSError_le_coeffL1 hn hrepair hs G.bwNormalize
      _ ≤ (K + 1) * (G.bwNormalize.bwNorm * B) :=
        mul_le_mul_of_nonneg_left
          G.bwNormalize.coeffL1_le_bwNorm_mul_coefficientRadiusBound
          (by linarith [hrepair.2.1])
      _ ≤ (K + 1) * (1 * B) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hrepair.2.1])
        exact mul_le_mul_of_nonneg_right (Form.bwNorm_bwNormalize_le_one G)
          (Form.coefficientRadiusBound_pos n D).le
      _ = (K + 1) * B := by ring
  · exact mul_nonneg (by linarith [hrepair.2.1])
      (Form.coefficientRadiusBound_pos n D).le

/-- Eventual integrability is the exact form needed by the expectation split. -/
def HasIntegrableGaps (n D : ℕ) : Prop :=
  ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
    Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
    Integrable
      (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D)

/-- The repository's fixed-degree certificate discharges the gap-integrability interface. -/
theorem hasIntegrableGaps {n D : ℕ} (hn : 3 ≤ n) : HasIntegrableGaps n D := by
  obtain ⟨k₀, K, hrepair⟩ := exists_fixedDegreeRepair (D := D) hn
  refine ⟨k₀, hrepair.1, ?_⟩
  intro s hs
  exact ⟨integrable_sphereSOSError_law (by omega) hrepair hs,
    integrable_sphereSOSError_bwNormalize (by omega) hrepair hs⟩

end GapRegularity
end AverageCase
end OptimalConvergenceRates

end
