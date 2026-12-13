import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledFifthSection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorRows

/-! Uniform bounds for all coefficient ratios of the projective denominator
on a real physical line. Only the length of the tangent in the chart enters. -/

noncomputable section

open Complex Polynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_denominator_coeff_bound {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (U : ChartFrame n)
    (v : Fin n → ℝ) {K : ℝ} (hK : ‖U v‖ ≤ K) (k : ℕ) :
    let A := realParabolaPolynomial v 0 (rationalDenominator d p U)
    |A.coeff k/A.coeff 0| ≤ (2+2*(n:ℝ)*K^2)^d := by
  intro A
  let S := 1+∑ i, p i^2
  let B := 2+2*(n:ℝ)*K^2
  let L := projectiveParabolaPolynomial (realSlice v) 0 (rationalDenominator d p U)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans hK
  have hp : 0 ≤ ∑ i, p i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS : 0 < S := by dsimp [S]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h₀ : A.coeff 0=S^d := by
    rw [coeff_zero_eq_eval_zero,show A.eval 0=_ from realParabolaPolynomial_eval v 0 _ 0,
      eval_rationalDenominator]
    simp [S]
  have hcoeff : L.coeff k=(A.coeff k:ℂ) := by
    have hz : realSlice (0 : Fin n → ℝ)=0 := by ext i; simp [realSlice]
    simpa only [hz] using realParabolaPolynomial_coeff v 0 (rationalDenominator d p U) k
  have Hb (z : ℂ) (hz : ‖z‖=1) : ‖L.eval z‖ ≤ (B*S)^d := by
    have hval : L.eval z=chartDenominator (realSlice p+z • realSlice (U v))^d := by
      change (projectiveParabolaPolynomial _ _ _).eval z=_
      rw [projectiveParabolaPolynomial_eval,evalComplex_rationalDenominator,smul_zero,add_zero,map_smul,complexFrame_real]
    rw [hval,norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    let w := realSlice p+z • realSlice (U v)
    have hterm (i : Fin n) : ‖w i^2‖ ≤ 2*p i^2+2*K^2 := by
      have hv : |U v i| ≤ K := (norm_le_pi_norm _ i).trans hK
      have hb : ‖w i‖ ≤ |p i|+K := by
        apply (norm_add_le _ _).trans
        change ‖(p i:ℂ)‖+‖z*(U v i:ℂ)‖ ≤ _
        rw [norm_mul,hz,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
        linarith
      rw [norm_pow]
      apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      nlinarith only [sq_nonneg (|p i|-K),sq_abs (p i)]
    have hh := (norm_sum_le (univ : Finset (Fin n)) (fun i ↦ w i^2)).trans (sum_le_sum (fun i _ ↦ hterm i))
    rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    change ‖1+∑ i, w i^2‖ ≤ B*S
    apply (norm_add_le _ _).trans
    rw [norm_one]
    dsimp only [B,S]
    nlinarith only [hh,hp,mul_nonneg (mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sq_nonneg K)) hp]
  have h := circle_coefficient_bound L (pow_nonneg (mul_nonneg hB hS.le) _) Hb k
  rw [hcoeff,Complex.norm_real,Real.norm_eq_abs,mul_pow] at h
  rw [abs_div,h₀,abs_of_pos (pow_pos hS _)]
  exact (div_le_iff₀ (pow_pos hS _)).mpr h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
