import OptimalConvergenceRates.AverageCase.Kostlan.FullProjectiveJet
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Exact variation of a homogeneous Taylor block of any degree. In the
physical chart the multiplier is the truncated denominator divided by
the full denominator, including for cubic and quartic slots in degree four. -/

noncomputable section
open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem truncTotal_homogeneous_product {n j m : ℕ} (hj : j ≤ m) (D A : MvPolynomial (Fin n) ℝ)
    (hA : A.IsHomogeneous j) :
    MvPowerSeries.truncTotal (m+1) ((D*A : MvPolynomial _ ℝ) : MvPowerSeries _ ℝ) =
      MvPowerSeries.truncTotal (m-j+1) (D : MvPowerSeries _ ℝ) * A := by
  apply MvPolynomial.ext
  intro i
  rw [MvPowerSeries.coeff_truncTotal_eq_ite,MvPolynomial.coeff_coe,coeff_mul,coeff_mul]
  have hterm (u : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) (hu : u ∈ Finset.antidiagonal i) :
      u.1.degree+u.2.degree = i.degree := by
    simpa only [map_add] using congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hu)
  by_cases hi : i.degree < m+1
  · rw [if_pos hi]
    apply Finset.sum_congr rfl
    intro u hu
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,MvPolynomial.coeff_coe]
    by_cases h : u.2.degree = j
    · have h' := hterm u hu
      rw [if_pos (by omega)]
    · simp [hA.coeff_eq_zero h]
  · rw [if_neg hi]
    symm
    apply Finset.sum_eq_zero
    intro u hu
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,MvPolynomial.coeff_coe]
    by_cases h : u.2.degree = j
    · have h' := hterm u hu
      rw [if_neg (by omega),zero_mul]
    · simp [hA.coeff_eq_zero h]

theorem jetMul_homogeneous_value {n m j : ℕ} (hj : j ≤ m) (D : MvPolynomial (Fin n) ℝ)
    (S : JetSpace n m) (hS : S.val.IsHomogeneous j) (w : Fin n → ℝ) :
    eval w (jetMul (D : MvPowerSeries (Fin n) ℝ) S).val =
      eval w (MvPowerSeries.truncTotal (m-j+1) (D : MvPowerSeries (Fin n) ℝ)) * eval w S.val := by
  have he := truncTotal_homogeneous_product hj D S.val hS
  rw [MvPolynomial.coe_mul] at he
  exact (congrArg (eval w) he).trans (map_mul ..)

theorem pure_projective_block_value {n d j : ℕ} (hj : j ≤ 2*d) (p : Fin n → ℝ) (U : ChartFrame n)
    (S : JetSpace n (2*d)) (hS : S.val.IsHomogeneous j) (w : Fin n → ℝ) :
    let D := rationalDenominator d p U
    let D' := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries (Fin n) ℝ)
    affineProjectiveValue ((fullProjectiveJet (d := d) p U).symm S) (p+U w) =
      eval w S.val * (eval w D'/eval w D) := by
  intro D D'
  have he := jetMul_homogeneous_value hj D S hS w
  exact (fullProjectiveJet_realization (d := d) p U S w).trans
    ((congrArg (fun z : ℝ ↦ z / eval w D) he).trans (by change (eval w D' * eval w S.val) / eval w D = _; ring))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
