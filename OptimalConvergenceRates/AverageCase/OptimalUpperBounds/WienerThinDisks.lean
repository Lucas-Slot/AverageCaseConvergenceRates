import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerAxisProjection

/-! Wiener norms on a bidisk compressed in one coordinate. The contribution
of positive transverse powers is at most the compression ratio times the bulk norm. -/

noncomputable section
open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def normalDegree (e : Bool) (i : ℕ × ℕ) := if e then i.2 else i.1

theorem normalDegree_add (e : Bool) (i j : ℕ × ℕ) : normalDegree e (i+j)=normalDegree e i+normalDegree e j := by
  cases e <;> rfl

theorem normalDegree_eq_zero (e : Bool) (i : ℕ × ℕ) : normalDegree e i=0 ↔ onWienerAxis e i := by
  cases e <;> rfl

abbrev DiskCompression := Set.Icc (0:ℝ) 1

def wienerThin (e : Bool) (r : DiskCompression) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ (r:ℝ)^(normalDegree e i) • seriesMonomial i) 1 (fun i ↦ by
    simpa [norm_smul,Real.norm_of_nonneg r.property.1] using pow_le_one₀ r.property.1 r.property.2 (n := normalDegree e i))

theorem wienerThin_norm (e : Bool) (r : DiskCompression) : ‖wienerThin e r‖ ≤ 1 :=
  coefficientSeriesLift_norm _ zero_le_one _

@[simp] theorem wienerThin_monomial (e : Bool) (r : DiskCompression) (i : ℕ × ℕ) :
    wienerThin e r (seriesMonomial i)=(r:ℝ)^(normalDegree e i) • seriesMonomial i :=
  coefficientSeriesLift_monomial ..

theorem wienerThin_axis (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    wienerAxis e (wienerThin e r F)=wienerAxis e F := by
  have H : (wienerAxis e).comp (wienerThin e r)=wienerAxis e := by
    apply coefficientSeries_ext
    intro i
    by_cases h : onWienerAxis e i
    · simp [wienerAxis_monomial,h,(normalDegree_eq_zero e i).mpr h]
    · simp [wienerAxis_monomial,h]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem wienerThin_off_axis (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    ‖wienerThin e r F-wienerAxis e F‖ ≤ (r:ℝ)*‖F‖ := by
  let col (i : ℕ × ℕ) := if onWienerAxis e i then (0:BidiskWiener) else
    (r:ℝ)^(normalDegree e i) • seriesMonomial i
  have hc (i : ℕ × ℕ) : ‖col i‖ ≤ (r:ℝ) := by
    unfold col
    split_ifs with h
    · simpa using r.property.1
    · have hpos : 1 ≤ normalDegree e i := Nat.one_le_iff_ne_zero.mpr (fun he ↦ h ((normalDegree_eq_zero e i).mp he))
      simpa [norm_smul,Real.norm_of_nonneg r.property.1] using pow_le_pow_of_le_one r.property.1 r.property.2 hpos
  have he : wienerThin e r-wienerAxis e=coefficientSeriesLift col r hc := by
    apply coefficientSeries_ext
    intro i
    by_cases h : onWienerAxis e i
    · simp [col,h,wienerAxis_monomial,(normalDegree_eq_zero e i).mpr h]
    · simp [col,h,wienerAxis_monomial]
  have hnorm := (he ▸ coefficientSeriesLift_norm col r.property.1 hc : ‖wienerThin e r-wienerAxis e‖ ≤ (r:ℝ))
  exact ((wienerThin e r-wienerAxis e).le_opNorm F).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

theorem wienerThin_shift (e : Bool) (r : DiskCompression) (i : ℕ × ℕ) (F : BidiskWiener) :
    wienerThin e r (wienerShift i F)=(r:ℝ)^(normalDegree e i) • wienerShift i (wienerThin e r F) := by
  have H : (wienerThin e r).comp (wienerShift i)=(r:ℝ)^(normalDegree e i) • ((wienerShift i).comp (wienerThin e r)) := by
    apply coefficientSeries_ext
    intro j
    simp [normalDegree_add,pow_add,smul_smul]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

theorem wienerThin_mul (e : Bool) (r : DiskCompression) (F G : BidiskWiener) :
    wienerThin e r (wienerMul F G)=wienerMul (wienerThin e r F) (wienerThin e r G) := by
  have H : (wienerThin e r).comp (wienerMul F)=(wienerMul (wienerThin e r F)).comp (wienerThin e r) := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,wienerThin_monomial,map_smul]
    rw [wienerMul_comm F,wienerMul_monomial,wienerThin_shift,wienerMul_comm,wienerMul_monomial]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L G) H

theorem wienerThin_low (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    wienerThin e r (wienerLow F)=wienerLow (wienerThin e r F) := by
  have H : (wienerThin e r).comp wienerLow=wienerLow.comp (wienerThin e r) := by
    apply coefficientSeries_ext
    intro i
    simp only [ContinuousLinearMap.comp_apply,wienerLow,coefficientSeriesLift_monomial,wienerLowColumn,
      wienerThin_monomial,map_smul]
    split_ifs <;> simp
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener ↦ L F) H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
