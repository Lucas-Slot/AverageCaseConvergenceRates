/-
  OptimalConvergenceRates/AverageCase/LowerBounds/FixedOrderRepair.lean

  A single sphere SOS order repairs every uniformly bounded quartic.
-/
import OptimalConvergenceRates.AverageCase.Defs
import OptimalConvergenceRates.QuarticConvergence.Sphere.FixedDegree

open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open QuarticConvergence SphereBallTransfers

/-- There is a fixed sphere SOS order at which every quartic bounded in absolute value by `A` on
the sphere becomes feasible after adding one uniform multiple of `A`. -/
theorem fixedOrderRepair_spec :
    ∃ (k₀ : ℕ) (K : ℝ),
      2 ≤ k₀ ∧ 1 ≤ K ∧
      ∀ (p : MvPolynomial (Fin 5) ℝ) (A : ℝ),
        p.totalDegree ≤ 4 → 0 ≤ A →
        (∀ x, x ∈ sphereSet 5 → |MvPolynomial.eval x p| ≤ A) →
        SphereSOSMod (p + MvPolynomial.C (K * A)) k₀ := by
  obtain ⟨C₀, r₀, hC₀, hr₀, hcert⟩ :=
    quarticSphereFixedDegreeCertificate (n := 5) (d := 4) (by omega)
  let k₀ := max 2 r₀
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
    have hosc : spherePolyMax p - spherePolyMin p ≤ 2 * A := by
      linarith
    have hk₀Real : (1 : ℝ) ≤ k₀ := by
      exact_mod_cast (le_trans (by omega : 1 ≤ 2) (le_max_left 2 r₀))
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
    have hbase := hcert p k₀ hdegree (le_max_right 2 r₀)
    have hbase' : SphereSOSMod (p + MvPolynomial.C q) k₀ := by
      convert hbase using 1
      simp only [map_add, map_sub, map_neg, q]
      ring_nf
    have hgap :
        SphereSOSMod (MvPolynomial.C (K * A - q) : MvPolynomial (Fin 5) ℝ) k₀ :=
      sphereSOSMod_const (sub_nonneg.mpr hq)
    have hadd := hbase'.add hgap
    convert hadd using 1
    simp only [map_add, map_sub, map_neg]
    ring_nf

end AverageCase
end OptimalConvergenceRates

end
