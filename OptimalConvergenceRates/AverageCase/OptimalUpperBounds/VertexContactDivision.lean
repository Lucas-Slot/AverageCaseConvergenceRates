import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ContactWienerRows

/-! A bounded contact inverse at the singular pencil X²Y²+C(X). The
multiplier may take a constant value at the origin. This choice fixes
the constant term of the pure polynomial throughout the homotopy. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexDivision where
  multiplier : BidiskWiener →L[ℝ] BidiskWiener
  slide : BidiskWiener →L[ℝ] BidiskWiener
  transverse : BidiskWiener →L[ℝ] BidiskWiener
  pure : BidiskWiener →L[ℝ] BidiskWiener
  mixed : BidiskWiener →L[ℝ] ℝ

/-- The input norm when the vertex height is `t²`. -/
def vertexWeight (t : ℝ) (f : BidiskWiener) : ℝ := ‖f‖ + ‖wienerVertical f‖/t

/-- Geometric backward division of the first row by Y²+c. -/
def vertexRowQuotient (c : ℝ) :=
  (conicDivisionOperator (0,2) (0,0) c).comp (wienerRow 1)

/-- Scalar remainder in the first row at degree zero or one in Y. -/
def vertexRowScalar (c : ℝ) (j : ℕ) : BidiskWiener →L[ℝ] ℝ :=
  (lp.evalCLM ℝ _ 1 (0,j)).comp (wienerRow 1 - c • vertexRowQuotient c)

/-- The vertical quotient used as a horizontal slide. -/
def vertexRowSlide (c : ℝ) := wienerVertical.comp (vertexRowQuotient c)

/-- Axis multiplier that cancels the entire vertical row. -/
def vertexRowMultiplier (t l c : ℝ) := (t^2)⁻¹ • (wienerVertical - l • vertexRowSlide c)

/-- Residual after removing the two lowest rows. -/
def vertexResidual (t l c : ℝ) (S T : BidiskWiener) :
    BidiskWiener →L[ℝ] BidiskWiener :=
  1 - (wienerMul S).comp (vertexRowMultiplier t l c) - (wienerMul T).comp (vertexRowSlide c) -
    (vertexRowScalar c 0).smulRight (seriesMonomial (1,0)) -
    (vertexRowScalar c 1).smulRight (seriesMonomial (1,1))

/-- The two columns `S,T` are `Q-XQ_X` and `Q_X/2` at zero mixed parameter. -/
def vertexBaseDivision (t l c : ℝ) (S T : BidiskWiener) : VertexDivision where
  multiplier := vertexRowMultiplier t l c
  slide := vertexRowSlide c
  transverse := (wienerBackward (2,1)).comp (vertexResidual t l c S T)
  pure := wienerLine.comp (vertexResidual t l c S T) +
    (vertexRowScalar c 0).smulRight (seriesMonomial (1,0))
  mixed := vertexRowScalar c 1

private theorem wienerShift_origin : wienerShift (0,0) = 1 := by
  apply coefficientSeries_ext
  rintro ⟨i,j⟩; simp

theorem vertex_base_division {t l c : ℝ} (ht : 0 < t) (hc : |c| ≤ 1/2)
    (S T : BidiskWiener) (hS : wienerVertical S = t^2 • seriesMonomial (0,0))
    (hS' : wienerRow 1 S = 0) (hT : wienerVertical T = l • seriesMonomial (0,0))
    (hT' : wienerRow 1 T = seriesMonomial (0,2) + c • seriesMonomial (0,0))
    (f : BidiskWiener) :
    let D := vertexBaseDivision t l c S T
    wienerMul S (D.multiplier f) + wienerMul T (D.slide f) +
      wienerShift (2,1) (D.transverse f) + D.pure f + D.mixed f • seriesMonomial (1,1) = f ∧
    wienerLine (D.pure f) = D.pure f ∧ wienerVertical (D.pure f) = 0 ∧
      wienerRow 1 (D.pure f) = vertexRowScalar c 0 f • seriesMonomial (0,0) ∧
    wienerVertical (D.slide f) = D.slide f ∧ wienerVertical (D.multiplier f) = D.multiplier f := by
  intro D
  let V := vertexRowSlide c f
  let A := vertexRowMultiplier t l c f
  let u := vertexRowScalar c 0 f
  let d := vertexRowScalar c 1 f
  let g := vertexResidual t l c S T f
  have hg : g = f - wienerMul S A - wienerMul T V - u • seriesMonomial (1,0) -
      d • seriesMonomial (1,1) := rfl
  have hV : wienerVertical V = V := wienerVertical_retract _
  have hA' : A = (t^2)⁻¹ • (wienerVertical f-l • V) := rfl
  have hA : wienerVertical A = A := by rw [hA',map_smul,map_sub,map_smul,hV,wienerVertical_retract]
  have hsum : t^2 • A = wienerVertical f - l • V := by
    rw [hA',smul_smul,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_smul]
  have h₀ : wienerVertical g = 0 := by
    rw [hg]
    simp only [map_sub,map_smul,wienerVertical_mul,hS,hT,hA,hV,wienerVertical_monomial]
    simp [wienerShift_origin,hsum]
  have hrow := (vertex_row_division hc (wienerRow 1 f)).1
  change wienerShift (0,2) V + c • V + (u • seriesMonomial (0,0) +
    d • seriesMonomial (0,1)) = wienerVertical (wienerRow 1 f) at hrow
  rw [wienerVertical_row] at hrow
  have h₁ : wienerRow 1 g = 0 := by
    rw [hg]
    simp only [map_sub,map_smul,wienerRow_mul_vertical _ _ _ hV,
      wienerRow_mul_vertical _ _ _ hA,hS',hT',map_add,map_zero,wienerRow_monomial,ite_true]
    simp [wienerShift_origin,← hrow] <;> abel
  have H := contact_monomial_division g h₀ h₁
  have hl (k : ℕ) : (wienerRow k).comp wienerLine = wienerLine.comp (wienerRow k) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hi : i = k <;> by_cases hj : j = 0 <;> simp [hi,hj]
  have hv : wienerVertical (wienerLine g) = 0 := by
    simpa [h₀] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) (hl 0)
  have hr : wienerRow 1 (wienerLine g) = 0 := by
    simpa [h₁] using congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L g) (hl 1)
  have hp : D.pure f = wienerLine g + u • seriesMonomial (1,0) := rfl
  refine ⟨?_,?_,?_,?_,hV,hA⟩
  · rw [hp]
    change wienerMul S A + wienerMul T V + wienerShift (2,1) (wienerBackward (2,1) g) +
      (wienerLine g + u • seriesMonomial (1,0)) + d • seriesMonomial (1,1) = f
    abel_nf at H hg ⊢
    linear_combination (norm := abel) H + hg
  · simp [hp,wienerLine_retract]
  · simp [hp,hv]
  · simp [hp,hr,u]

/-- Separate costs of the contact multiplier, the two spatial components and
the polynomial parameters. The linear and mixed parameters are uniformly
bounded even when the vertex height tends to zero. -/
theorem vertex_base_bounds {t l c K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hc : |c| ≤ 1/2) (hl : |l| ≤ K*t) (S T : BidiskWiener)
    (hS : ‖S‖ ≤ K) (hT : ‖T‖ ≤ K) (f : BidiskWiener) :
    let D := vertexBaseDivision t l c S T
    let B := vertexWeight t f
    ‖D.slide f‖ ≤ 2*B ∧ |D.mixed f| ≤ 2*B ∧ |vertexRowScalar c 0 f| ≤ 2*B ∧
    ‖D.multiplier f‖ ≤ 3*K*B/t ∧
    ‖D.transverse f‖ ≤ 12*K^2*B/t ∧ ‖D.pure f‖ ≤ 12*K^2*B/t := by
  intro D B
  let V := vertexRowSlide c f
  let A := vertexRowMultiplier t l c f
  let u := vertexRowScalar c 0 f
  let d := vertexRowScalar c 1 f
  let g := vertexResidual t l c S T f
  have hf : ‖f‖ ≤ B := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) ht.le)
  have hB := (norm_nonneg _).trans hf
  have haxis : ‖wienerVertical f‖ ≤ t*B := by
    change ‖wienerVertical f‖ ≤ t*(‖f‖+‖wienerVertical f‖/t)
    field_simp
    linarith only [mul_nonneg ht.le (norm_nonneg f)]
  obtain ⟨_,hv,hu,hd⟩ := vertex_row_division hc (wienerRow 1 f)
  have hf' := mul_le_mul_of_nonneg_left ((wienerRow_le 1 f).trans hf) (by norm_num : (0 : ℝ) ≤ 2)
  have hV : ‖V‖ ≤ 2*B := hv.trans hf'
  have hu' : |u| ≤ 2*B := hu.trans hf'
  have hd' : |d| ≤ 2*B := hd.trans hf'
  have hA : ‖A‖ ≤ 3*K*B/t := by
    change ‖(t^2)⁻¹ • (wienerVertical f-l • V)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg _),← div_eq_inv_mul,
      div_le_div_iff₀ (sq_pos_of_pos ht) ht]
    have h₁ := norm_sub_le (wienerVertical f) (l • V)
    rw [norm_smul,Real.norm_eq_abs] at h₁
    have h₂ := mul_le_mul hl hV (norm_nonneg _) (mul_nonneg (by linarith) ht.le)
    have h₃ : t*B ≤ K*t*B := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht.le hK) hB
    nlinarith only [mul_le_mul_of_nonneg_right (h₁.trans (add_le_add haxis h₂)) ht.le,
      mul_le_mul_of_nonneg_right h₃ ht.le]
  have hg : g = f - wienerMul S A - wienerMul T V - u • seriesMonomial (1,0) -
      d • seriesMonomial (1,1) := rfl
  have hnorm : ‖g‖ ≤ ‖f‖+K*(3*K*B/t)+K*(2*B)+|u|+|d| := by
    rw [hg]
    calc
      _ ≤ ‖f‖ + ‖wienerMul S A‖ + ‖wienerMul T V‖ +
          ‖u • seriesMonomial (1,0)‖ + ‖d • seriesMonomial (1,1)‖ := by
        grw [norm_sub_le,norm_sub_le,norm_sub_le,norm_sub_le]
      _ ≤ _ := by
        simp only [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs]
        gcongr
        · exact (wienerMul_bound _ _).trans (mul_le_mul hS hA (norm_nonneg _) (by linarith))
        · exact (wienerMul_bound _ _).trans (mul_le_mul hT hV (norm_nonneg _) (by linarith))
  have hk : 1 ≤ K^2 := one_le_pow₀ hK
  have hbt : B ≤ K^2*B/t := (le_div_iff₀ ht).mpr
    ((mul_le_of_le_one_right hB ht').trans (le_mul_of_one_le_left hB hk))
  have hkt : K*B ≤ K^2*B/t := (le_div_iff₀ ht).mpr
    ((mul_le_of_le_one_right (mul_nonneg (by linarith) hB) ht').trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [hK,sq_nonneg (K-1)]) hB))
  have hres : ‖g‖ ≤ 10*K^2*B/t := by
    calc
      _ ≤ 5*B + K*(3*K*B/t) + 2*(K*B) := by linarith only [hnorm,hf,hu',hd']
      _ ≤ _ := by linear_combination 5*hbt + 2*hkt
  refine ⟨hV,hd',hu',hA,?_,?_⟩
  · have hh := ((wienerBackward (2,1)).le_opNorm g).trans
      (mul_le_of_le_one_left (norm_nonneg _) (wienerBackward_norm _))
    exact hh.trans (hres.trans (div_le_div_of_nonneg_right (by gcongr <;> norm_num) ht.le))
  · change ‖wienerLine g + u • seriesMonomial (1,0)‖ ≤ _
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs]
    have hh := wienerLine.le_opNorm g
    have hline := hh.trans (mul_le_of_le_one_left (norm_nonneg _) wienerLine_norm)
    calc
      _ ≤ 10*K^2*B/t + 2*(K^2*B/t) :=
        add_le_add (hline.trans hres) (hu'.trans (mul_le_mul_of_nonneg_left hbt (by norm_num)))
      _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
