import OptimalConvergenceRates.AverageCase.UpperBounds.SafeStereographicInverse
import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventLocalFactors
import OptimalConvergenceRates.AverageCase.UpperBounds.CenteredContinuousFactor

/-!
# Intrinsic ambient local factors

Each intrinsic sphere local minimum selects its preferred rational chart.  The chart quadratic
factors are pulled back by the globally smooth safe inverse.  A single deterministic radius is
chosen small enough both for disjointness and for the exact Taylor-square identity.
-/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- The `r`th local quadratic factor pulled back to ambient coordinates through the preferred
safe inverse chart. -/
def sphereLocalQuadraticFactor {d D : ℕ} (G : Form (d + 1) D)
    (p : SphereLocalMinimum G) (r : Fin d) (x : Fin (d + 1) → ℝ) : ℝ :=
  let sign := preferredChartSign p.1
  let u := preferredChartCoordinate p.1
  chartLocalQuadraticFactor sign G u r (safeStereographicInverse sign x - u)

theorem local_exact_of_ne_cutoff
    {d D q : ℕ} (hd : 0 < d) {a t L B : ℝ}
    (ha : 0 < a) (ha16 : a ≤ 1 / 16)
    (hL : 0 < L)
    (hcloseRadius : 32 * (d : ℝ) * L * a ≤ 1)
    {G : Form (d + 1) D} (hunit : G.bwNorm = 1)
    (hgood : GoodAtScale G t) (ht : 0 < t) (ht1 : t ≤ 1)
    (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ)
    (hx : x ∈ sphereSet (d + 1))
    (hcut : sphereLocalMinimumCutoff G a t p x ≠ 0)
    (hlocalPlus : ∀ (u z : Fin d → ℝ),
      euclideanNorm u ≤ 1 →
      stereographic (1 : ℝ) u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
      (∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d) →
      z ∈ closedBall (0 : Fin d → ℝ) 1 →
      8 * (d : ℝ) * L * ‖z‖ ≤ t →
      chartEvaluation 1 G (u + z) - chartEvaluation 1 G u =
        ∑ r : Fin d, chartLocalQuadraticFactor 1 G u r z ^ 2)
    (hlocalMinus : ∀ (u z : Fin d → ℝ),
      euclideanNorm u ≤ 1 →
      stereographic (-1 : ℝ) u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
      (∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d) →
      z ∈ closedBall (0 : Fin d → ℝ) 1 →
      8 * (d : ℝ) * L * ‖z‖ ≤ t →
      chartEvaluation (-1) G (u + z) - chartEvaluation (-1) G u =
        ∑ r : Fin d, chartLocalQuadraticFactor (-1) G u r z ^ 2) :
    centeredPolynomialRoot G.toMvPolynomial p.1 ^ 2 +
        ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
      MvPolynomial.eval x
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) := by
  have hat : 0 < a * t := mul_pos ha ht
  have hdist : dist x p.1 < a * t :=
    dist_lt_of_sphereLocalMinimumCutoff_ne_zero G hat p x hcut
  have hpNorm : euclideanNorm p.1 = 1 := euclideanNorm_eq_one_of_mem_sphereSet p.2.1
  have hxNorm : euclideanNorm x = 1 := euclideanNorm_eq_one_of_mem_sphereSet hx
  have hambient : ‖x - p.1‖ ≤ 1 / 4 := by
    calc
      ‖x - p.1‖ = dist x p.1 := by simp [dist_eq_norm]
      _ ≤ a * t := hdist.le
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left ht1 ha.le
      _ = a := mul_one a
      _ ≤ 1 / 16 := ha16
      _ ≤ 1 / 4 := by norm_num
  let sign : ℝ := preferredChartSign p.1
  let u : Fin d → ℝ := preferredChartCoordinate p.1
  let v : Fin d → ℝ := stereographicInverse sign x
  let z : Fin d → ℝ := v - u
  have hsign : sign ^ 2 = 1 := by simp [sign, preferredChartSign_sq]
  have hphemi : 0 ≤ sign * p.1 (Fin.last d) := by
    simpa [sign] using preferredChartSign_mul_last_nonneg p.1
  have hu : euclideanNorm u ≤ 1 := by
    simpa [u] using preferredChartCoordinate_le_one p.2.1
  have hpReconstruct : stereographic sign u = p.1 := by
    simpa [sign, u] using stereographic_preferredChartCoordinate p.2.1
  obtain ⟨_hpden, _hpdenUpper, hxden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hpNorm hxNorm hphemi hambient
  have hxdenpos : 0 < 1 + sign * x (Fin.last d) := by linarith
  have hxReconstruct : stereographic sign v = x := by
    exact stereographic_stereographicInverse_of_ne hsign hxNorm (ne_of_gt hxdenpos)
  have hv : v ∈ innerChartOuterBall d := by
    exact stereographicInverse_mem_outerBall_near_hemisphere
      hsign hpNorm hxNorm hphemi hambient
  have huOuter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, mem_closedBall, dist_zero_right]
    exact (norm_le_one_of_euclideanNorm_le_one hu).trans (by norm_num)
  have hsegment : ∀ s ∈ Icc (0 : ℝ) 1, u + s • z ∈ innerChartOuterBall d := by
    intro s hs
    simpa [z] using (innerChartOuterBall_isConvex d).add_smul_sub_mem huOuter hv hs
  have hzBound : ‖z‖ ≤ 4 * ‖x - p.1‖ := by
    simpa [z, v, u, preferredChartCoordinate] using
      norm_stereographicInverse_sub_le_near_hemisphere
        hsign hpNorm hxNorm hphemi hambient
  have hzOne : z ∈ closedBall (0 : Fin d → ℝ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖z‖ ≤ 4 * ‖x - p.1‖ := hzBound
      _ ≤ 4 * (a * t) := by
        gcongr
        simpa [dist_eq_norm] using hdist.le
      _ ≤ 4 * ((1 / 16) * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have hzClose : 8 * (d : ℝ) * L * ‖z‖ ≤ t := by
    have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hzPatch : ‖z‖ ≤ 4 * (a * t) := hzBound.trans (by
      gcongr
      simpa [dist_eq_norm] using hdist.le)
    calc
      8 * (d : ℝ) * L * ‖z‖ ≤
          8 * (d : ℝ) * L * (4 * (a * t)) :=
        mul_le_mul_of_nonneg_left hzPatch
          (mul_nonneg (mul_nonneg (by norm_num) hdreal.le) hL.le)
      _ = (32 * (d : ℝ) * L * a) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hcloseRadius ht.le
      _ = t := one_mul t
  have hsafe : safeStereographicInverse sign x = v := by
    simpa [v] using safeStereographicInverse_eq_near_hemisphere
      hsign hpNorm hxNorm hphemi hambient
  have hchart : chartEvaluation sign G (u + z) - chartEvaluation sign G u =
      ∑ r : Fin d, chartLocalQuadraticFactor sign G u r z ^ 2 := by
    have hpMem : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial := by
      rw [hpReconstruct]
      exact p.2
    by_cases hpLast : 0 ≤ p.1 (Fin.last d)
    · have hs : sign = 1 := by simp [sign, preferredChartSign, hpLast]
      simpa [hs] using hlocalPlus u z hu (by simpa [hs] using hpMem)
        hsegment hzOne hzClose
    · have hpLastNeg : p.1 (Fin.last d) < 0 := lt_of_not_ge hpLast
      have hs : sign = -1 := by simp [sign, preferredChartSign, hpLast]
      simpa [hs] using hlocalMinus u z hu (by simpa [hs] using hpMem)
        hsegment hzOne hzClose
  have hsum : ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
      MvPolynomial.eval x G.toMvPolynomial - MvPolynomial.eval p.1 G.toMvPolynomial := by
    have huz : u + z = v := by simp [z]
    calc
      ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
          ∑ r : Fin d, chartLocalQuadraticFactor sign G u r z ^ 2 := by
            apply Finset.sum_congr rfl
            intro r _hr
            simp [sphereLocalQuadraticFactor, sign, u, z, hsafe]
      _ = chartEvaluation sign G (u + z) - chartEvaluation sign G u := hchart.symm
      _ = MvPolynomial.eval x G.toMvPolynomial -
          MvPolynomial.eval p.1 G.toMvPolynomial := by
            simp only [chartEvaluation, huz, hxReconstruct, hpReconstruct, Form.eval]
  rw [hsum, centeredPolynomialRoot_sq G.toMvPolynomial p.1 p.2.1]
  simp [MvPolynomial.eval_sub, MvPolynomial.eval_C]

end OptimalConvergenceRates.AverageCase.UpperBounds
