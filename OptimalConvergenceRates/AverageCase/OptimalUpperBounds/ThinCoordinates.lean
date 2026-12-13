import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinVelocityBounds

/-! Multiplying coefficients by positive diagonal weights identifies the
thin-disk norm with the ordinary real Wiener norm. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerDiagonal (w : ℕ × ℕ → ℝ) (K : ℝ) (hw : ∀ i, |w i| ≤ K) :
    BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ w i • seriesMonomial i) K
    (fun i ↦ by simpa [norm_smul,Real.norm_eq_abs] using hw i)

@[simp] theorem wienerDiagonal_monomial (w K hw i) :
    wienerDiagonal w K hw (seriesMonomial i)=w i • seriesMonomial i := coefficientSeriesLift_monomial ..

theorem wienerDiagonal_apply (w K hw) (F : BidiskWiener) (i : ℕ × ℕ) :
    wienerDiagonal w K hw F i=w i*F i := by
  let c := lp.evalCLM ℝ (fun _ : ℕ × ℕ ↦ ℝ) 1 i
  have H : c.comp (wienerDiagonal w K hw)=w i • c := by
    apply coefficientSeries_ext
    intro j
    simp only [ContinuousLinearMap.comp_apply,wienerDiagonal_monomial,map_smul,ContinuousLinearMap.smul_apply]
    change w j*(lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j (1:ℝ) i)=w i*(lp.single (E := fun _ : ℕ × ℕ ↦ ℝ) 1 j (1:ℝ) i)
    by_cases h : i=j <;> simp [h,lp.coeFn_single,Pi.single_apply,eq_comm]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℝ ↦ L F) H

theorem wienerThin_apply (e : Bool) (r : DiskCompression) (F : BidiskWiener) (i : ℕ × ℕ) :
    wienerThin e r F i=(r:ℝ)^(normalDegree e i)*F i := by
  apply wienerDiagonal_apply (fun j ↦ (r:ℝ)^(normalDegree e j)) 1
    (fun j ↦ by rw [abs_of_nonneg (pow_nonneg r.property.1 _)]; exact pow_le_one₀ r.property.1 r.property.2)

def thinWeight (r t : DiskCompression) (i : ℕ × ℕ) : ℝ :=
  1+((r:ℝ)^2)⁻¹*(r:ℝ)^(normalDegree true i)+((t:ℝ)^2)⁻¹*(t:ℝ)^(normalDegree false i)

theorem thinWeight_bounds (r t : DiskCompression) (i : ℕ × ℕ) :
    1 ≤ thinWeight r t i ∧ thinWeight r t i ≤ 1+((r:ℝ)^2)⁻¹+((t:ℝ)^2)⁻¹ := by
  have hr := r.property.1
  have ht := t.property.1
  unfold thinWeight
  constructor
  · linarith only [show 0 ≤ ((r:ℝ)^2)⁻¹*(r:ℝ)^(normalDegree true i) by positivity,
      show 0 ≤ ((t:ℝ)^2)⁻¹*(t:ℝ)^(normalDegree false i) by positivity]
  · gcongr <;> exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by assumption) (by first | exact r.property.2 | exact t.property.2))

def thinCoordinates (r t : DiskCompression) : BidiskWiener ≃L[ℝ] BidiskWiener :=
  let w := thinWeight r t
  let K := 1+((r:ℝ)^2)⁻¹+((t:ℝ)^2)⁻¹
  let A := wienerDiagonal w K (fun i ↦ (abs_of_pos (zero_lt_one.trans_le (thinWeight_bounds r t i).1)).le.trans
    (thinWeight_bounds r t i).2)
  let B := wienerDiagonal (fun i ↦ (w i)⁻¹) 1 (fun i ↦ by
    rw [abs_of_nonneg (by dsimp only [w]; positivity [ (thinWeight_bounds r t i).1 ])]
    exact inv_le_one_of_one_le₀ (thinWeight_bounds r t i).1)
  ContinuousLinearEquiv.equivOfInverse A B
    (by intro F; apply lp.ext; funext i; simp only [A,B,wienerDiagonal_apply]; rw [← mul_assoc,inv_mul_cancel₀,one_mul]; exact (zero_lt_one.trans_le (thinWeight_bounds r t i).1).ne')
    (by intro F; apply lp.ext; funext i; simp only [A,B,wienerDiagonal_apply]; rw [← mul_assoc,mul_inv_cancel₀,one_mul]; exact (zero_lt_one.trans_le (thinWeight_bounds r t i).1).ne')

theorem thinCoordinates_norm (r t : DiskCompression) (F : BidiskWiener) :
    ‖thinCoordinates r t F‖ = thinSize r t F := by
  have hn := coefficient_norm_sum (thinCoordinates r t F)
  have hh := ((coefficient_norm_sum F).add ((coefficient_norm_sum (wienerThin true r F)).mul_left
    (((r:ℝ)^2)⁻¹))).add ((coefficient_norm_sum (wienerThin false t F)).mul_left (((t:ℝ)^2)⁻¹))
  apply hn.unique
  apply hh.congr_fun
  intro i
  simp only [thinCoordinates,ContinuousLinearEquiv.equivOfInverse_apply,wienerDiagonal_apply,wienerThin_apply,norm_mul,Real.norm_eq_abs,abs_pow,abs_of_nonneg r.property.1,
    abs_of_nonneg t.property.1,abs_of_nonneg (zero_le_one.trans (thinWeight_bounds r t i).1)]
  unfold thinWeight
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
