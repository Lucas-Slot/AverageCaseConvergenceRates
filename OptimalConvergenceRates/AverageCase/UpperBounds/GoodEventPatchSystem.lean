import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventExteriorGap

/-!
# Unified good-event patch system

One deterministic radius is chosen simultaneously for local quadratic factorization,
pairwise-disjoint cutoffs, and the quantitative exterior gap.
-/

open Finset Set Metric MvPolynomial
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem exists_uniform_goodEvent_patchSystem
    {d D : ℕ} (hd : 0 < d) (q : ℕ) :
    ∃ a B : ℝ, 0 < a ∧ a ≤ 1 / 16 ∧ 0 < B ∧
      ∀ (G : Form (d + 1) D) (t : ℝ),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          HasScaledJetBoundAt q t B (sphereLocalMinimumCutoff G a t p) x) ∧
        (∀ (p r : SphereLocalMinimum G), p ≠ r →
          ∀ x : Fin (d + 1) → ℝ,
            sphereLocalMinimumCutoff G a t p x = 0 ∨
              sphereLocalMinimumCutoff G a t r x = 0) ∧
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          x ∈ sphereSet (d + 1) →
          sphereLocalMinimumCutoff G a t p x ≠ 0 →
          centeredPolynomialRoot G.toMvPolynomial p.1 ^ 2 +
              ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
            MvPolynomial.eval x
              (G.toMvPolynomial - MvPolynomial.C
                (spherePolyMin G.toMvPolynomial))) ∧
        (∀ x ∈ sphereSet (d + 1),
          (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
          (a / (8 * (d : ℝ))) ^ 2 * t ^ 3 ≤
            MvPolynomial.eval x
              (G.toMvPolynomial - MvPolynomial.C
                (spherePolyMin G.toMvPolynomial))) := by
  obtain ⟨Lp, Bp, hLp, _hBp, hplus⟩ :=
    exists_uniform_goodEvent_chartLocalQuadraticFactors (1 : ℝ) hd (by norm_num) q
  obtain ⟨Lm, Bm, hLm, _hBm, hminus⟩ :=
    exists_uniform_goodEvent_chartLocalQuadraticFactors (-1 : ℝ) hd (by norm_num) q
  obtain ⟨Hp, hHp, hHplus⟩ := exists_uniform_chartJet_lipschitz (1 : ℝ) d D 1
  obtain ⟨Hm, hHm, hHminus⟩ := exists_uniform_chartJet_lipschitz (-1 : ℝ) d D 1
  obtain ⟨ρ, hρ, hρquarter, hsep⟩ :=
    exists_uniform_sphereLocalMinimizer_separation (D := D) hd
  let L : ℝ := Lp + Lm + Hp + Hm
  have hL : 0 < L := by dsimp [L]; linarith
  have hdreal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let a : ℝ := min (ρ / 4) (1 / (64 * (d : ℝ) * L))
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min (div_pos hρ (by norm_num))
      (div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hdreal) hL))
  have haSep : a ≤ ρ / 4 := min_le_left _ _
  have haSmall : a ≤ 1 / (64 * (d : ℝ) * L) := min_le_right _ _
  have ha16 : a ≤ 1 / 16 := by linarith
  have hcloseRadius : 32 * (d : ℝ) * L * a ≤ 1 := by
    calc
      32 * (d : ℝ) * L * a ≤
          32 * (d : ℝ) * L * (1 / (64 * (d : ℝ) * L)) := by
        exact mul_le_mul_of_nonneg_left haSmall
          (mul_nonneg (mul_nonneg (by norm_num) hdreal.le) hL.le)
      _ = 1 / 2 := by field_simp [ne_of_gt hdreal, ne_of_gt hL] <;> ring
      _ ≤ 1 := by norm_num
  have hgapRadius : 4 * (d : ℝ) * L * a ≤ 1 := by
    have hnonneg : 0 ≤ (d : ℝ) * L * a :=
      mul_nonneg (mul_nonneg hdreal.le hL.le) ha.le
    nlinarith
  obtain ⟨B, hB, hcutoffJet⟩ :=
    exists_scaledPatchCutoff_jet_bound (Fin (d + 1) → ℝ) q ha
  refine ⟨a, B, ha, ha16, hB, ?_⟩
  intro G t hunit hgood ht ht1
  have hplusG := hplus G t hunit.le hgood ht ht1
  have hminusG := hminus G t hunit.le hgood ht ht1
  have hHplusG := hHplus G hunit.le
  have hHminusG := hHminus G hunit.le
  have hLpL : Lp ≤ L := by dsimp [L]; linarith
  have hLmL : Lm ≤ L := by dsimp [L]; linarith
  have hHpL : Hp ≤ L := by dsimp [L]; linarith
  have hHmL : Hm ≤ L := by dsimp [L]; linarith
  have hHessianPlus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian 1 G v - chartHessian 1 G u‖ ≤ L * ‖v - u‖ := by
    intro u hu v hv
    exact (hHplusG u hu v hv).2.trans
      (mul_le_mul_of_nonneg_right hHpL (norm_nonneg _))
  have hHessianMinus : ∀ u ∈ innerChartOuterBall d, ∀ v ∈ innerChartOuterBall d,
      ‖chartHessian (-1) G v - chartHessian (-1) G u‖ ≤ L * ‖v - u‖ := by
    intro u hu v hv
    exact (hHminusG u hu v hv).2.trans
      (mul_le_mul_of_nonneg_right hHmL (norm_nonneg _))
  refine ⟨fun p x ↦ hcutoffJet t p.1 x ht, ?_, ?_, ?_⟩
  · intro p r hpr x
    by_contra hboth
    push Not at hboth
    have hat : 0 < a * t := mul_pos ha ht
    have hpx : dist x p.1 < a * t :=
      dist_lt_of_sphereLocalMinimumCutoff_ne_zero G hat p x hboth.1
    have hrx : dist x r.1 < a * t :=
      dist_lt_of_sphereLocalMinimumCutoff_ne_zero G hat r x hboth.2
    have hprval : p.1 ≠ r.1 := fun h ↦ hpr (Subtype.ext h)
    have hfar := hsep G t hunit hgood ht ht1 p.1 p.2 r.1 r.2 hprval
    have hnear : ‖r.1 - p.1‖ < 2 * a * t := by
      calc
        ‖r.1 - p.1‖ = dist p.1 r.1 := by simp [dist_eq_norm, norm_sub_rev]
        _ ≤ dist p.1 x + dist x r.1 := dist_triangle _ _ _
        _ < a * t + a * t := add_lt_add (by simpa [dist_comm] using hpx) hrx
        _ = 2 * a * t := by ring
    have htwoa : 2 * a < ρ := by linarith
    have : ‖r.1 - p.1‖ < ρ * t :=
      hnear.trans_le (mul_le_mul_of_nonneg_right htwoa.le ht.le)
    exact (not_lt_of_ge hfar.le) this
  · intro p x hx hcut
    apply local_exact_of_ne_cutoff (q := q) (B := B) hd ha ha16 hL hcloseRadius
      hunit hgood ht ht1 p x hx hcut
    · intro u z hu hp hsegment hz hclose
      exact (hplusG u z hu hp hsegment hz (hclose.trans' (by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLpL
            (mul_nonneg (by positivity) (Nat.cast_nonneg d)))
          (norm_nonneg z)))).1
    · intro u z hu hp hsegment hz hclose
      exact (hminusG u z hu hp hsegment hz (hclose.trans' (by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLmL
            (mul_nonneg (by positivity) (Nat.cast_nonneg d)))
          (norm_nonneg z)))).1
  · exact centered_eval_lower_outside_goodEvent_localMinimizerCores
      hd ha ha16 hL hgapRadius hunit hgood ht ht1 hHessianPlus hHessianMinus

end OptimalConvergenceRates.AverageCase.UpperBounds
