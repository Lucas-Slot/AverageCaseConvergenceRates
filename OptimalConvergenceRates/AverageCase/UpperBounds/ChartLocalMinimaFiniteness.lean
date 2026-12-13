import OptimalConvergenceRates.AverageCase.UpperBounds.ChartLocalMinimaSeparation
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Basic

/-!
# Finiteness of good spherical local minima

The quantitative chart separation theorem makes each chart local-minimum set discrete. Its compactness
then makes it finite, and the two-chart cover transfers finiteness to the intrinsic local-minimum set.
-/

open MvPolynomial Finset Matrix Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

/-- Local minima represented in the closed inner ball of one rational sphere chart. -/
def chartLocalMinimizerSet {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D) :
    Set (Fin d → ℝ) :=
  innerChartBall d ∩ stereographic sign ⁻¹' sphereLocalMinimizerSet G.toMvPolynomial

@[simp] theorem mem_chartLocalMinimizerSet {d D : ℕ} {sign : ℝ}
    {G : Form (d + 1) D} {u : Fin d → ℝ} :
    u ∈ chartLocalMinimizerSet sign G ↔
      euclideanNorm u ≤ 1 ∧
        stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial :=
  Iff.rfl

theorem GoodAtScale.chartLocalMinimizerSet_isClosed {d D : ℕ}
    (sign : ℝ) (hd : 0 < d) (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t : ℝ}
    (hunit : G.bwNorm = 1) (hgood : GoodAtScale G t) (ht : 0 < t) :
    IsClosed (chartLocalMinimizerSet sign G) := by
  obtain ⟨L, hL, hsep⟩ :=
    exists_uniform_chart_localMinimizer_separation sign hd hsign
  let c : ℝ := 2 * (d : ℝ) * L
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let r : ℝ := t / c
  have hr : 0 < r := div_pos ht hc
  apply Metric.isClosed_of_pairwise_le_dist hr
  intro u hu v hv huv
  have hfar := hsep G t hunit hgood ht u v hu.1 hu.2 hv.1 hv.2 huv
  have hnorm : r < ‖v - u‖ := by
    apply (div_lt_iff₀ hc).2
    calc
      t < c * ‖v - u‖ := by simpa [c] using hfar
      _ = ‖v - u‖ * c := by ring
  simpa [dist_eq_norm, norm_sub_rev] using hnorm.le

theorem GoodAtScale.chartLocalMinimizerSet_isCompact {d D : ℕ}
    (sign : ℝ) (hd : 0 < d) (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t : ℝ}
    (hunit : G.bwNorm = 1) (hgood : GoodAtScale G t) (ht : 0 < t) :
    IsCompact (chartLocalMinimizerSet sign G) :=
  (innerChartBall_isCompact d).of_isClosed_subset
    (hgood.chartLocalMinimizerSet_isClosed sign hd hsign hunit ht)
    (inter_subset_left)


theorem GoodAtScale.chartLocalMinimizerSet_isDiscrete {d D : ℕ}
    (sign : ℝ) (hd : 0 < d) (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t : ℝ}
    (hunit : G.bwNorm = 1) (hgood : GoodAtScale G t) (ht : 0 < t) :
    IsDiscrete (chartLocalMinimizerSet sign G) := by
  obtain ⟨L, hL, hunique⟩ :=
    exists_uniform_eq_of_chart_localMinimizers_close sign hd hsign
  let c : ℝ := 2 * (d : ℝ) * L
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let r : ℝ := t / c
  have hr : 0 < r := div_pos ht hc
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro u hu
  refine ⟨Metric.ball u r, Metric.isOpen_ball, ?_⟩
  ext v
  constructor
  · rintro ⟨hvball, hv⟩
    have hnorm : ‖v - u‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hvball
    have hscaled : c * ‖v - u‖ < t := by
      rw [show c * ‖v - u‖ = ‖v - u‖ * c by ring]
      exact (lt_div_iff₀ hc).mp (by simpa [r] using hnorm)
    have huv : u = v := hunique G t hunit hgood ht u v
      hu.1 hu.2 hv.1 hv.2 (by simpa [c] using hscaled.le)
    simp [huv]
  · intro hv
    have hvu : v = u := by simpa using hv
    subst v
    exact ⟨Metric.mem_ball_self hr, hu⟩

theorem GoodAtScale.chartLocalMinimizerSet_finite {d D : ℕ}
    (sign : ℝ) (hd : 0 < d) (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t : ℝ}
    (hunit : G.bwNorm = 1) (hgood : GoodAtScale G t) (ht : 0 < t) :
    (chartLocalMinimizerSet sign G).Finite :=
  (hgood.chartLocalMinimizerSet_isCompact sign hd hsign hunit ht).finite
    (hgood.chartLocalMinimizerSet_isDiscrete sign hd hsign hunit ht)

theorem GoodAtScale.sphereLocalMinimizerSet_finite {d D : ℕ}
    (hd : 0 < d) {G : Form (d + 1) D} {t : ℝ}
    (hunit : G.bwNorm = 1) (hgood : GoodAtScale G t) (ht : 0 < t) :
    (sphereLocalMinimizerSet G.toMvPolynomial).Finite := by
  have hplus := hgood.chartLocalMinimizerSet_finite (1 : ℝ) hd (by norm_num) hunit ht
  have hminus := hgood.chartLocalMinimizerSet_finite (-1 : ℝ) hd (by norm_num) hunit ht
  apply ((hplus.image (stereographic 1)).union
    (hminus.image (stereographic (-1)))).subset
  intro x hx
  have hxsum : ∑ i, x i ^ 2 = 1 := by
    simpa only [SphereBallTransfers.sphereSet, SphereBallTransfers.sphereQuadratic,
      map_sum, map_pow, eval_X,
      Set.mem_ofPred_eq] using hx.1
  have hxnorm : euclideanNorm x = 1 := by
    unfold euclideanNorm
    rw [hxsum]
    norm_num
  rcases exists_inner_stereographic_preimage x hxnorm with h | h
  · obtain ⟨u, hu, hux⟩ := h
    left
    exact ⟨u, ⟨hu, by simpa [hux] using hx⟩, hux⟩
  · obtain ⟨u, hu, hux⟩ := h
    right
    exact ⟨u, ⟨hu, by simpa [hux] using hx⟩, hux⟩

end OptimalConvergenceRates.AverageCase.UpperBounds
