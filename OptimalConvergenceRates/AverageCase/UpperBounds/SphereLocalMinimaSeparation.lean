import OptimalConvergenceRates.AverageCase.UpperBounds.StereographicInverseRegular

/-!
# Uniform intrinsic separation of good sphere local minima

The preferred chart of the first minimum remains regular at any sufficiently nearby second
minimum.  The inverse-chart Lipschitz estimate then transfers asymmetric chart uniqueness to
an intrinsic ambient separation bound of order `t`.
-/

open Finset Set
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

private theorem eq_of_sphereLocalMinimizers_ambient_close
    {d D : ℕ} (hd : 0 < d) {sign L t : ℝ}
    (hsign : sign ^ 2 = 1) (hL : 0 < L)
    {G : Form (d + 1) D} (hunit : G.bwNorm = 1)
    (hgood : GoodAtScale G t) (ht : 0 < t)
    (hunique : ∀ (u v : Fin d → ℝ),
      euclideanNorm u ≤ 1 →
      stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial →
      v ∈ innerChartOuterBall d →
      stereographic sign v ∈ sphereLocalMinimizerSet G.toMvPolynomial →
      2 * (d : ℝ) * L * ‖v - u‖ ≤ t → u = v)
    {x y : Fin (d + 1) → ℝ}
    (hx : x ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hy : y ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (hxhemi : 0 ≤ sign * x (Fin.last d))
    (hquarter : ‖y - x‖ ≤ 1 / 4)
    (hscaled : 8 * (d : ℝ) * L * ‖y - x‖ ≤ t) :
    x = y := by
  let u : Fin d → ℝ := stereographicInverse sign x
  let v : Fin d → ℝ := stereographicInverse sign y
  have hxnorm : euclideanNorm x = 1 :=
    euclideanNorm_eq_one_of_mem_sphereSet hx.1
  have hynorm : euclideanNorm y = 1 :=
    euclideanNorm_eq_one_of_mem_sphereSet hy.1
  have huden : 0 < 1 + sign * x (Fin.last d) := by linarith
  obtain ⟨_hxden, _hxdenUpper, hyden⟩ :=
    inverseDenominator_bounds_near_hemisphere hsign hxnorm hynorm hxhemi hquarter
  have hydenpos : 0 < 1 + sign * y (Fin.last d) := by linarith
  have hureconstruct : stereographic sign u = x := by
    exact stereographic_stereographicInverse_of_ne hsign hxnorm (ne_of_gt huden)
  have hvreconstruct : stereographic sign v = y := by
    exact stereographic_stereographicInverse_of_ne hsign hynorm (ne_of_gt hydenpos)
  have hu : euclideanNorm u ≤ 1 := by
    exact euclideanNorm_stereographicInverse_le_one hxnorm hxhemi
  have hv : v ∈ innerChartOuterBall d := by
    exact stereographicInverse_mem_outerBall_near_hemisphere
      hsign hxnorm hynorm hxhemi hquarter
  have hcoord : ‖v - u‖ ≤ 4 * ‖y - x‖ := by
    exact norm_stereographicInverse_sub_le_near_hemisphere
      hsign hxnorm hynorm hxhemi hquarter
  have hclose : 2 * (d : ℝ) * L * ‖v - u‖ ≤ t := by
    calc
      2 * (d : ℝ) * L * ‖v - u‖ ≤
          2 * (d : ℝ) * L * (4 * ‖y - x‖) := by gcongr
      _ = 8 * (d : ℝ) * L * ‖y - x‖ := by ring
      _ ≤ t := hscaled
  have huv : u = v := hunique u v hu (by simpa [hureconstruct] using hx)
    hv (by simpa [hvreconstruct] using hy) hclose
  calc
    x = stereographic sign u := hureconstruct.symm
    _ = stereographic sign v := by rw [huv]
    _ = y := hvreconstruct

/-- Distinct local minima on a good sphere are separated in ambient sup norm by a deterministic
multiple of the curvature scale. -/
theorem exists_uniform_sphereLocalMinimizer_separation
    {d D : ℕ} (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        ∀ x ∈ sphereLocalMinimizerSet G.toMvPolynomial,
        ∀ y ∈ sphereLocalMinimizerSet G.toMvPolynomial,
          x ≠ y → ρ * t < ‖y - x‖ := by
  obtain ⟨Lp, hLp, hp⟩ :=
    exists_uniform_eq_of_chart_localMinimizers_close_outer (D := D) (1 : ℝ) hd (by norm_num)
  obtain ⟨Lm, hLm, hm⟩ :=
    exists_uniform_eq_of_chart_localMinimizers_close_outer (D := D) (-1 : ℝ) hd (by norm_num)
  let L : ℝ := Lp + Lm
  have hL : 0 < L := by dsimp [L]; positivity
  let c : ℝ := 16 * (d : ℝ) * L
  have hc : 0 < c := by dsimp [c]; positivity
  let ρ : ℝ := min (1 / 4) c⁻¹
  have hρ : 0 < ρ := lt_min (by norm_num) (inv_pos.mpr hc)
  have hρquarter : ρ ≤ 1 / 4 := min_le_left _ _
  have hρc : ρ * c ≤ 1 := by
    have hle : ρ ≤ c⁻¹ := min_le_right _ _
    calc
      ρ * c ≤ c⁻¹ * c := mul_le_mul_of_nonneg_right hle hc.le
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hc)
  refine ⟨ρ, hρ, hρquarter, ?_⟩
  intro G t hunit hgood ht ht1 x hx y hy hxy
  apply lt_of_not_ge
  intro hnear
  have hquarter : ‖y - x‖ ≤ 1 / 4 := by
    calc
      ‖y - x‖ ≤ ρ * t := hnear
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left ht1 hρ.le
      _ = ρ := mul_one ρ
      _ ≤ 1 / 4 := hρquarter
  have hcoef : 8 * (d : ℝ) * L * ρ ≤ 1 := by
    calc
      8 * (d : ℝ) * L * ρ = (ρ * c) / 2 := by simp [c]; ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hρc (by norm_num)
      _ ≤ 1 := by norm_num
  have hscaledL : 8 * (d : ℝ) * L * ‖y - x‖ ≤ t := by
    calc
      8 * (d : ℝ) * L * ‖y - x‖ ≤
          8 * (d : ℝ) * L * (ρ * t) := by gcongr
      _ = (8 * (d : ℝ) * L * ρ) * t := by ring
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right hcoef ht.le
      _ = t := one_mul t
  have hxeq : x = y := by
    by_cases hxlast : 0 ≤ x (Fin.last d)
    · apply eq_of_sphereLocalMinimizers_ambient_close (D := D) hd
        (sign := 1) (L := Lp) (t := t) (by norm_num) hLp
        hunit hgood ht (hp G t hunit hgood ht) hx hy
      · simpa using hxlast
      · exact hquarter
      · calc
          8 * (d : ℝ) * Lp * ‖y - x‖ ≤ 8 * (d : ℝ) * L * ‖y - x‖ := by
            gcongr
            dsimp [L]
            linarith
          _ ≤ t := hscaledL
    · have hxlastneg : x (Fin.last d) < 0 := lt_of_not_ge hxlast
      apply eq_of_sphereLocalMinimizers_ambient_close (D := D) hd
        (sign := -1) (L := Lm) (t := t) (by norm_num) hLm
        hunit hgood ht (hm G t hunit hgood ht) hx hy
      · simp
        exact hxlastneg.le
      · exact hquarter
      · calc
          8 * (d : ℝ) * Lm * ‖y - x‖ ≤ 8 * (d : ℝ) * L * ‖y - x‖ := by
            gcongr
            dsimp [L]
            linarith
          _ ≤ t := hscaledL
  exact hxy hxeq

end OptimalConvergenceRates.AverageCase.UpperBounds
