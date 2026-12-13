import OptimalConvergenceRates.AverageCase.UpperBounds.SharpRootBudget
import OptimalConvergenceRates.AverageCase.UpperBounds.RadialExteriorRoot

/-! Natural-scale squared jets of the compact radial square root. -/

open Finset Set Filter MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The exterior gap at scale `t³` converts the sharp weighted root recurrence into the
natural squared derivative scale `t^(3j)`. -/
theorem exists_centeredCompactRadialRoot_naturalJetBudget {n D : ℕ}
    (hn : 3 ≤ n) (q : ℕ) {beta0 : ℝ} (hbeta0 : 0 < beta0) :
    ∃ Aroot : ℝ, 0 < Aroot ∧
      ∀ (G : Form n D), G.bwNorm = 1 →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ x, x ∈ sphereSet n →
        beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x →
        ∀ j, j ≤ q →
          t ^ (3 * j) *
              ‖iteratedFDeriv ℝ j (centeredCompactRadialRoot G beta0 t) x‖ ^ 2 ≤
            Aroot ^ 2 := by
  obtain ⟨Croot, hCroot, hsharp⟩ :=
    exists_centeredCompactRadialRoot_sharpJetBudget (D := D) hn q
  let b : ℝ := min beta0 1
  have hbpos : 0 < b := by
    dsimp [b]
    exact lt_min hbeta0 zero_lt_one
  have hb1 : b ≤ 1 := by exact min_le_right _ _
  have hbbeta : b ≤ beta0 := by exact min_le_left _ _
  let bq : ℝ := b ^ q
  have hbqpos : 0 < bq := by dsimp [bq]; positivity
  have hbq1 : bq ≤ 1 := by
    dsimp [bq]
    exact pow_le_one₀ hbpos.le hb1
  let R : ℝ := 2 * Form.coefficientRadiusBound n D + 1
  have hRpos : 0 < R := by
    dsimp [R]
    linarith [Form.coefficientRadiusBound_pos n D]
  let Aroot : ℝ := Croot / bq + R + 1
  have hAroot : 0 < Aroot := by
    dsimp [Aroot]
    positivity
  refine ⟨Aroot, hAroot, ?_⟩
  intro G hunit t ht ht1 x hx hxgap j hjq
  let w := centeredCompactRadialRoot G beta0 t
  have hwpos : 0 < w x := by
    dsimp [w]
    exact centeredCompactRadialRoot_pos G hbeta0 ht hxgap
  have hwSq : w x ^ 2 = centeredCompactRadialEvaluation G x := by
    have ha : 0 < beta0 * t ^ 3 / 4 := by positivity
    have htwo : 2 * (beta0 * t ^ 3 / 4) ≤
        centeredCompactRadialEvaluation G x := by
      have hgap0 : 0 < beta0 * t ^ 3 := by positivity
      linarith
    dsimp [w]
    unfold centeredCompactRadialRoot
    rw [safeSqrt_eq_sqrt ha htwo, Real.sq_sqrt]
    exact hxgap.trans' (mul_pos hbeta0 (pow_pos ht 3)).le
  by_cases hjzero : j = 0
  · subst j
    have hvalue : centeredCompactRadialEvaluation G x ≤
        2 * Form.coefficientRadiusBound n D := by
      rw [centeredCompactRadialEvaluation_eq_on_sphere G hx]
      exact centeredForm_eval_le_two_coefficientRadiusBound (by omega) G hunit ⟨x, hx⟩
    have hnorm : ‖iteratedFDeriv ℝ 0 w x‖ ^ 2 = w x ^ 2 := by
      simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
    change t ^ (3 * 0) * ‖iteratedFDeriv ℝ 0 w x‖ ^ 2 ≤ Aroot ^ 2
    simp only [Nat.mul_zero, pow_zero, one_mul]
    rw [hnorm, hwSq]
    have hRle : 2 * Form.coefficientRadiusBound n D ≤ R := by
      dsimp [R]
      linarith
    have hRA : R ≤ Aroot := by
      dsimp [Aroot]
      have : 0 ≤ Croot / bq := div_nonneg hCroot.le hbqpos.le
      linarith
    have hAone : 1 ≤ Aroot := by
      dsimp [Aroot]
      have : 0 ≤ Croot / bq := div_nonneg hCroot.le hbqpos.le
      linarith [hRpos]
    calc
      centeredCompactRadialEvaluation G x ≤ R := hvalue.trans hRle
      _ ≤ Aroot := hRA
      _ ≤ Aroot ^ 2 := by nlinarith
  · have hjpos : 1 ≤ j := by omega
    let Rj : ℝ := ‖iteratedFDeriv ℝ j w x‖
    have hsharpj : w x ^ (j - 1) * Rj ≤ Croot := by
      dsimp [Rj, w]
      exact hsharp G hunit hbeta0 ht ht1 x hx hxgap j hjpos hjq
    have hsharpNonneg : 0 ≤ w x ^ (j - 1) * Rj := by
      apply mul_nonneg (pow_nonneg hwpos.le _)
      dsimp [Rj]
      exact norm_nonneg _
    have hsharpSq : (w x ^ (j - 1) * Rj) ^ 2 ≤ Croot ^ 2 := by
      nlinarith
    have hgapSq : beta0 * t ^ 3 ≤ w x ^ 2 := by simpa [hwSq]
    have hgapPow : (beta0 * t ^ 3) ^ (j - 1) ≤ (w x ^ 2) ^ (j - 1) :=
      pow_le_pow_left₀ (mul_nonneg hbeta0.le (pow_nonneg ht.le 3)) hgapSq _
    have hweighted : (beta0 * t ^ 3) ^ (j - 1) * Rj ^ 2 ≤ Croot ^ 2 := by
      calc
        (beta0 * t ^ 3) ^ (j - 1) * Rj ^ 2 ≤
            (w x ^ 2) ^ (j - 1) * Rj ^ 2 := by gcongr
        _ = (w x ^ (j - 1) * Rj) ^ 2 := by
          have hp : (w x ^ 2) ^ (j - 1) = (w x ^ (j - 1)) ^ 2 := by
            rw [← pow_mul, ← pow_mul]
            congr 1
            omega
          rw [hp, mul_pow]
        _ ≤ Croot ^ 2 := hsharpSq
    have ht3one : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
    have hbetaScaled : beta0 ^ (j - 1) * (t ^ (3 * j) * Rj ^ 2) ≤
        Croot ^ 2 := by
      have hjexp : 3 * j = 3 * (j - 1) + 3 := by omega
      calc
        beta0 ^ (j - 1) * (t ^ (3 * j) * Rj ^ 2) =
            t ^ 3 * ((beta0 * t ^ 3) ^ (j - 1) * Rj ^ 2) := by
              rw [hjexp, pow_add, mul_pow, pow_mul]
              ring
        _ ≤ t ^ 3 * Croot ^ 2 := by
          exact mul_le_mul_of_nonneg_left hweighted (pow_nonneg ht.le 3)
        _ ≤ Croot ^ 2 := by
          nlinarith [sq_nonneg Croot]
    have hbq_le : bq ≤ beta0 ^ (j - 1) := by
      calc
        bq = b ^ q := rfl
        _ ≤ b ^ (j - 1) := pow_le_pow_of_le_one hbpos.le hb1 (by omega)
        _ ≤ beta0 ^ (j - 1) := pow_le_pow_left₀ hbpos.le hbbeta _
    have htarget_nonneg : 0 ≤ t ^ (3 * j) * Rj ^ 2 :=
      mul_nonneg (pow_nonneg ht.le _) (sq_nonneg _)
    have hbqScaled : bq * (t ^ (3 * j) * Rj ^ 2) ≤ Croot ^ 2 :=
      (mul_le_mul_of_nonneg_right hbq_le htarget_nonneg).trans hbetaScaled
    have hscaledDiv : t ^ (3 * j) * Rj ^ 2 ≤ Croot ^ 2 / bq := by
      rw [le_div_iff₀ hbqpos]
      simpa [mul_comm] using hbqScaled
    have hdivSq : Croot ^ 2 / bq ≤ (Croot / bq) ^ 2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (sq_nonneg Croot) (sq_pos_of_pos hbqpos) (by
        nlinarith [sq_nonneg (bq - 1)])
    have hCA : Croot / bq ≤ Aroot := by
      dsimp [Aroot]
      linarith [hRpos]
    have hCdiv_nonneg : 0 ≤ Croot / bq := div_nonneg hCroot.le hbqpos.le
    change t ^ (3 * j) * Rj ^ 2 ≤ Aroot ^ 2
    exact hscaledDiv.trans (hdivSq.trans ((sq_le_sq₀ hCdiv_nonneg hAroot.le).2 hCA))

end OptimalConvergenceRates.AverageCase.UpperBounds
