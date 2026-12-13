import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexProjectiveBlock
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactTiltRatio
import OptimalConvergenceRates.AverageCase.Kostlan.UniformRationalJets

/-! Uniform Taylor-tail estimates for the physical rational multiplier
on a compact set of sampled centers and frames. -/

noncomputable section
open Set Metric Finset MvPolynomial Complex
open scoped Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem complex_polynomial_tail {n m q : ℕ} (D : MvPolynomial (Fin n) ℝ) (hd : D.totalDegree ≤ m)
    (w : Fin n → ℂ) (hw : ‖w‖ ≤ 1) :
    let E := (Finsupp.finite_of_degree_le (σ := Fin n) m).toFinset
    let T := MvPowerSeries.truncTotal q (D : MvPowerSeries (Fin n) ℝ)
    ‖evalComplex w (D-T)‖ ≤ (∑ e ∈ E, |D.coeff e|)*‖w‖^q := by
  intro E T
  let Q := D-T
  have hc (e) : Q.coeff e = if e.degree < q then 0 else D.coeff e := by
    change (D-T).coeff e = _
    rw [coeff_sub,MvPowerSeries.coeff_truncTotal_eq_ite,MvPolynomial.coeff_coe]
    split_ifs <;> simp
  have hQ (e) (he : e ∈ Q.support) : q ≤ e.degree ∧ e ∈ E ∧ Q.coeff e = D.coeff e := by
    have H := Finsupp.mem_support_iff.mp he
    have heq : ¬e.degree < q := fun h ↦ H ((hc e).trans (if_pos h))
    have hcoef := (hc e).trans (if_neg heq)
    have hD : e ∈ D.support := Finsupp.mem_support_iff.mpr (hcoef ▸ H)
    exact ⟨le_of_not_gt heq,(Finsupp.finite_of_degree_le (σ := Fin n) m).mem_toFinset.mpr ((MvPolynomial.le_totalDegree hD).trans hd),hcoef⟩
  change ‖MvPolynomial.eval₂ ofRealHom w Q‖ ≤ _
  rw [eval₂_eq',sum_mul]
  apply (norm_sum_le ..).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (fun e he ↦ (hQ e he).2.1) (fun _ _ _ ↦ by positivity))
  apply sum_le_sum
  intro e he
  rw [norm_mul,show ofRealHom (Q.coeff e) = (Q.coeff e : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,(hQ e he).2.2,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc _ ≤ ∏ i : Fin n, ‖w‖^(e i) := by
         apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
         intro i _
         rw [norm_pow]
         exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) _
       _ ≤ _ := by
         rw [prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]
         exact pow_le_pow_of_le_one (norm_nonneg _) hw (hQ e he).1

theorem uniform_denominator_tail (n d : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters p U‖ ≤ B →
      ∀ (q : ℕ) (w : Fin n → ℂ), ‖w‖ ≤ 1 →
      let D := rationalDenominator d p U
      ‖evalComplex w D - evalComplex w (MvPowerSeries.truncTotal q (D : MvPowerSeries _ ℝ))‖ ≤ C*‖w‖^q := by
  let E := (Finsupp.finite_of_degree_le (σ := Fin n) (2*d)).toFinset
  let P (v : FrameParameters n) := aeval (matrixAffineCoordinates v.1) ((1+∑ i : Fin n, (X i : MvPolynomial _ ℝ)^2)^d)
  have hc (e : Fin n →₀ ℕ) : Continuous (fun v ↦ (P v).coeff e) := by
    have hs (i : Fin n) : CoeffSmooth (fun v : FrameParameters n ↦ matrixAffineCoordinates v.1 i) := by
      apply CoeffSmooth.add (CoeffSmooth.scalar (by fun_prop))
      apply CoeffSmooth.sum
      intro j _
      exact (CoeffSmooth.scalar (by fun_prop)).mul (CoeffSmooth.const (X j))
    exact (CoeffSmooth.substitute _ _ hs e).continuous
  have hf : Continuous (fun v ↦ ∑ e ∈ E, |(P v).coeff e|) := continuous_finsetSum _ (fun i _ ↦ (hc i).abs)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : FrameParameters n) B).bddAbove_image hf.continuousOn
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro p U hp q w hw D
  rw [←map_sub]
  apply (complex_polynomial_tail D (rationalDenominator_degree d p U) w hw).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  exact (hC (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hp))).trans (le_max_left ..)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
