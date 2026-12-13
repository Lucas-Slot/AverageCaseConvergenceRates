import OptimalConvergenceRates.AverageCase.UpperBounds.RootFirstDerivative
import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventExactFactors

/-! Sharp finite-order jets for the radially extended exterior square root. -/

open Finset Set Filter Metric MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

def centeredCompactRadialEvaluation {n D : ℕ} (G : Form n D)
    (x : Fin n → ℝ) : ℝ :=
  compactRadialExtension
    (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) x

/-- The safe root threshold is one quarter of the exterior gap.  Thus the square identity holds
on a neighborhood of every sphere point where the exterior factor can contribute. -/
def centeredCompactRadialRoot {n D : ℕ} (G : Form n D) (beta0 t : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  safeSqrt ((beta0 * t ^ 3) / 4) (centeredCompactRadialEvaluation G x)

theorem centeredCompactRadialEvaluation_eq_on_sphere {n D : ℕ}
    (G : Form n D) {x : Fin n → ℝ} (hx : x ∈ sphereSet n) :
    centeredCompactRadialEvaluation G x = centeredFormEvaluation G x := by
  exact compactRadialExtension_eq_on_sphere
    (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) hx

theorem centeredCompactRadialEvaluation_contDiff {n D q : ℕ} (G : Form n D) :
    ContDiff ℝ q (centeredCompactRadialEvaluation G) := by
  exact compactRadialExtension_contDiff_order
    (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial))

theorem centeredCompactRadialRoot_contDiff {n D q : ℕ} (G : Form n D)
    {beta0 t : ℝ} (hbeta0 : 0 < beta0) (ht : 0 < t) :
    ContDiff ℝ q (centeredCompactRadialRoot G beta0 t) := by
  unfold centeredCompactRadialRoot
  exact (safeSqrt_contDiff (by positivity) q).comp
    (centeredCompactRadialEvaluation_contDiff G)

theorem centeredCompactRadialRoot_eventually_sq {n D : ℕ} (G : Form n D)
    {beta0 t : ℝ} (hbeta0 : 0 < beta0) (ht : 0 < t)
    {x : Fin n → ℝ} (hxgap : beta0 * t ^ 3 / 2 < centeredCompactRadialEvaluation G x) :
    (fun y ↦ centeredCompactRadialRoot G beta0 t y *
      centeredCompactRadialRoot G beta0 t y) =ᶠ[𝓝 x]
        centeredCompactRadialEvaluation G := by
  let a := (beta0 * t ^ 3) / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hmargin : 2 * a < centeredCompactRadialEvaluation G x := by
    dsimp [a]
    nlinarith [mul_pos hbeta0 (pow_pos ht 3)]
  have hnhds : {y : Fin n → ℝ | 2 * a < centeredCompactRadialEvaluation G y} ∈ 𝓝 x :=
    (isOpen_lt continuous_const
      (centeredCompactRadialEvaluation_contDiff (q := 0) G).continuous).mem_nhds hmargin
  filter_upwards [hnhds] with y hy
  have heq : centeredCompactRadialRoot G beta0 t y =
      Real.sqrt (centeredCompactRadialEvaluation G y) := by
    unfold centeredCompactRadialRoot
    exact safeSqrt_eq_sqrt ha hy.le
  rw [heq, Real.mul_self_sqrt]
  linarith

theorem centeredCompactRadialRoot_pos {n D : ℕ} (G : Form n D)
    {beta0 t : ℝ} (hbeta0 : 0 < beta0) (ht : 0 < t)
    {x : Fin n → ℝ} (hxgap : beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x) :
    0 < centeredCompactRadialRoot G beta0 t x := by
  have ha : 0 < (beta0 * t ^ 3) / 4 := by positivity
  have htwo : 2 * ((beta0 * t ^ 3) / 4) ≤ centeredCompactRadialEvaluation G x := by
    have hgap0 : 0 < beta0 * t ^ 3 := mul_pos hbeta0 (pow_pos ht 3)
    linarith
  unfold centeredCompactRadialRoot
  rw [safeSqrt_eq_sqrt ha htwo]
  exact Real.sqrt_pos.2 (lt_of_lt_of_le (mul_pos hbeta0 (pow_pos ht 3)) hxgap)

/-- The sharp root recurrence, including its Glaeser base case, gives a constant independent of
the gap scale `t`. -/
theorem exists_centeredCompactRadialRoot_sharpJetBudget {n D : ℕ}
    (hn : 3 ≤ n) (q : ℕ) :
    ∃ Croot : ℝ, 0 < Croot ∧
      ∀ (G : Form n D), G.bwNorm = 1 →
      ∀ {beta0 t : ℝ}, 0 < beta0 → 0 < t → t ≤ 1 →
      ∀ x, x ∈ sphereSet n →
        beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x →
        ∀ j, 1 ≤ j → j ≤ q →
          centeredCompactRadialRoot G beta0 t x ^ (j - 1) *
            ‖iteratedFDeriv ℝ j (centeredCompactRadialRoot G beta0 t) x‖ ≤ Croot := by
  have hnpos : 0 < n := by omega
  obtain ⟨H, hH, hFderiv⟩ :=
    exists_centeredCompactRadialExtension_deriv_bound (D := D) hnpos q
  obtain ⟨U, hU, hrootOne⟩ :=
    exists_centeredCompactRadialRoot_firstDerivative_bound (D := D) hn
  let R := 2 * Form.coefficientRadiusBound n D + 1
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [Form.coefficientRadiusBound_pos n D]
  obtain ⟨Croot, hCroot, hbudget⟩ :=
    exists_uniform_sharpRoot_jet_budget q hH.le hR hU.le
  refine ⟨Croot, hCroot, ?_⟩
  intro G hunit beta0 t hbeta0 ht ht1 x hx hxgap j hjpos hjq
  let F := centeredCompactRadialEvaluation G
  let w := centeredCompactRadialRoot G beta0 t
  have hgapStrict : beta0 * t ^ 3 / 2 < F x := by
    dsimp [F]
    have hgap0 : 0 < beta0 * t ^ 3 := mul_pos hbeta0 (pow_pos ht 3)
    linarith
  have hsq : (fun y ↦ w y * w y) =ᶠ[𝓝 x] F := by
    dsimp [w, F]
    exact centeredCompactRadialRoot_eventually_sq G hbeta0 ht hgapStrict
  have hwpos : 0 < w x := by
    dsimp [w, F] at hxgap ⊢
    exact centeredCompactRadialRoot_pos G hbeta0 ht hxgap
  have hwEqSqrt : w x = Real.sqrt (F x) := by
    have ha : 0 < (beta0 * t ^ 3) / 4 := by positivity
    dsimp [w, F] at hxgap ⊢
    unfold centeredCompactRadialRoot
    apply safeSqrt_eq_sqrt ha
    have hgap0 : 0 < beta0 * t ^ 3 := mul_pos hbeta0 (pow_pos ht 3)
    linarith
  have hvalue : F x ≤ 2 * Form.coefficientRadiusBound n D := by
    dsimp [F]
    rw [centeredCompactRadialEvaluation_eq_on_sphere G hx]
    exact centeredForm_eval_le_two_coefficientRadiusBound hnpos G hunit ⟨x, hx⟩
  have hwR : w x ≤ R := by
    rw [hwEqSqrt]
    apply (Real.sqrt_le_iff).2
    constructor
    · dsimp [R]
      linarith [Form.coefficientRadiusBound_pos n D]
    · have hB := Form.coefficientRadiusBound_pos n D
      dsimp [R]
      nlinarith [Real.sq_sqrt (le_trans (mul_pos hbeta0 (pow_pos ht 3)).le hxgap)]
  have hFsmooth : ContDiff ℝ q F := by
    dsimp [F]
    exact centeredCompactRadialEvaluation_contDiff G
  have hwsmooth : ContDiff ℝ q w := by
    dsimp [w]
    exact centeredCompactRadialRoot_contDiff G hbeta0 ht
  have hrootOne' : ‖iteratedFDeriv ℝ 1 w x‖ ≤ U := by
    apply hrootOne G hunit w x
    · exact hwsmooth.of_le (by exact_mod_cast (show 1 ≤ q by omega))
    · change (fun y ↦ w y * w y) =ᶠ[𝓝 x]
          compactRadialExtension
            (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) at hsq
      exact hsq
    · exact hwpos
  exact hbudget hFsmooth hwsmooth hsq hwpos hwR
    (fun k hk ↦ by
      dsimp [F]
      exact hFderiv G hunit k hk x hx)
    hrootOne' j hjpos hjq

end OptimalConvergenceRates.AverageCase.UpperBounds
