import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellQuartic

/-! # Retaining the initial quartic generator at the true trace center

Only the fourth angular row changes. Its weight is one at every grid radius. -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticReferenceRows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (Q : ℝ[X]) (i : Fin 4) :=
  if i=3 then ellipticAngularDerivative 4 Q else ellipticTaylorRows p i

theorem ellipticReferenceRows_degree (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ 4) (i : Fin 4) : (ellipticReferenceRows p Q i).natDegree ≤ i.val+1 := by
  by_cases hi : i=3
  · subst i; exact elliptic_angular_degree 4 le_rfl _ hQ
  · simpa only [ellipticReferenceRows, if_neg hi, ellipticTaylorRows] using
      elliptic_angular_degree (i.val+1) (by omega) (realBinaryRow p (i.val+1)) (binaryRow_degree _)

theorem elliptic_reference_error (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ 4) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i : Fin 5, |(realBinaryRow p 4).coeff i-Q.coeff i| ≤ δ)
    {T : ℝ} (hT : 0 < T) :
    ‖angularSeriesAt T (ellipticTaylorRows p)-angularSeriesAt T (ellipticReferenceRows p Q)‖ ≤
      ‖ellipticRotation‖*(20*δ) := by
  let q := realBinaryRow p 4
  let E := q-Q
  have hq : q.natDegree ≤ 4 := binaryRow_degree _
  have hd : E.natDegree ≤ 4 := (natDegree_sub_le ..).trans (max_le hq hQ)
  have he : angularSeriesAt T (ellipticTaylorRows p)-angularSeriesAt T (ellipticReferenceRows p Q) =
       homogeneousWiener 4 (ellipticAngularDerivative 4 E) := by
    have H₄ : ellipticAngularDerivative 4 E = ellipticAngularDerivative 4 q - ellipticAngularDerivative 4 Q := by
      simp only [ellipticAngularDerivative, E, map_sub, mul_sub]; ring
    rw [H₄,map_sub]
    simp only [angularSeriesAt, Fin.sum_univ_four, angularPolynomialAt, ellipticReferenceRows,
      if_neg (by decide : (0 : Fin 4) ≠ 3), if_neg (by decide : (1 : Fin 4) ≠ 3),
      if_neg (by decide : (2 : Fin 4) ≠ 3), if_pos rfl]
    norm_num only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, div_self (pow_ne_zero 3 hT.ne'), map_one, one_mul]
    change _ + homogeneousWiener 4 (ellipticAngularDerivative 4 q) - (_ + _) = _
    abel
  have hcoef (i : ℕ) : ‖E.coeff i‖ ≤ δ := by
    by_cases hi : i<5
    · simpa only [E,q,coeff_sub,Real.norm_eq_abs] using hc ⟨i,hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),norm_zero]
      exact hδ
  rw [he, ← elliptic_rotation_homogeneous 4 le_rfl E hd]
  apply (ellipticRotation.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  convert (homogeneousWiener_estimate 4 E hd hδ hcoef).2 using 1 <;> norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
