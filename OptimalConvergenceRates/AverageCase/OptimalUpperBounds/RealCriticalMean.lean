import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellSliceMean

/-! The real-well integral with the quartic frozen before the direction
is counted. The slope area and the quadratic weighted volume are taken
in the same direction. -/

noncomputable section

open Set Metric MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realCubicWindow (e v : Fin 2 → ℝ) (a δ b η : ℝ) : Set (Fin 4 → ℝ) :=
  (cubicHermiteMatrix (e 0) (e 1) (v 0) (v 1)).mulVec ⁻¹' rectangularBox ![a,δ,b,η]

theorem realCubicWindow_measurable (e v : Fin 2 → ℝ) (a δ b η : ℝ) :
    MeasurableSet (realCubicWindow e v a δ b η) :=
  measurableSet_Icc.preimage (cubicHermiteMatrix (e 0) (e 1) (v 0) (v 1)).toLin'.continuous_of_finiteDimensional.measurable

theorem realCubicWindow_volume {e v : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) (hv : v 0^2+v 1^2=1)
    {s a δ b η : ℝ} (hs : 0 < s) (hdet : s ≤ |vertexDet e v|) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) :
    volume (realCubicWindow e v a δ b η) ≤ ENNReal.ofReal (16*a*δ*b*η/s^4) := by
  let d := vertexDet e v
  have hd : 0 < |d| := hs.trans_le hdet
  have hw (i : Fin 4) : 0 ≤ (![a,δ,b,η] : Fin 4 → ℝ) i := by fin_cases i <;> assumption
  rw [realCubicWindow,cubicHermite_volume _ _ _ _ he hv (abs_pos.mp hd),←ofReal_measureReal (by exact measure_Icc_lt_top.ne),
    rectangularBox_volume _ hw,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : s^4 ≤ d^4 := (pow_le_pow_left₀ hs.le hdet 4).trans_eq (Even.pow_abs (by decide : Even 4) d)
  have HI := inv_anti₀ (pow_pos hs 4) hh
  simp only [Fin.prod_univ_four,cons_val_zero,cons_val_one,cons_val_two,cons_val_three,head_cons,cons_val_fin_one]
  change (d^4)⁻¹ * ((2*a)*(2*δ)*(2*b)*(2*η)) ≤ _
  calc _ ≤ (s^4)⁻¹*((2*a)*(2*δ)*(2*b)*(2*η)) := mul_le_mul_of_nonneg_right HI (by positivity)
       _ = _ := by ring

def realHessianSlopeCost (D B K τ : ℝ) :=
  ENNReal.ofReal (16*(B+1)^2*B^2*K*τ^9*(2*D+2*Real.log τ⁻¹))

theorem real_well_finite_mean {ι : Type*} (I : Finset ι) (q : Fin 5 → ℝ) (F : RealWellSlice → ℝ≥0∞)
    (e : ι → Fin 2 → ℝ) (Z : ι → Set (Fin 2 → ℝ)) (C : ι → Set (Fin 4 → ℝ)) {D B K τ R : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (A : ℝ≥0∞)
    (hi : ∀ i ∈ I, (e i 0)^2+(e i 1)^2=1 ∧ MeasurableSet (Z i) ∧ MeasurableSet (C i) ∧ volume (C i)*volume (Z i) ≤ A)
    (hF : ∀ z, F z ≠ 0 → ∃ i ∈ I, z.1 ∈ Z i ∧ z.2.1 ∈ C i ∧
      ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 (e i) D B τ ∧
      F z ≤ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum (e i) (z.2.2.1,z.2.1,q) R|)) :
    (∫⁻ z, F z) ≤ I.card*(realHessianSlopeCost D B K τ*A) := by
  classical
  let l := B*τ^2
  let m := (B+1)*τ
  have hl : 0 ≤ l := by dsimp only [l]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  let W (i : ι) := realWellSliceWeight (Z i) (C i) (e i) q D m l l m R K τ
  have hW (i) (hi' : i ∈ I) : Measurable (W i) :=
    (real_well_slice_measurable (hi i hi').2.1 (hi i hi').2.2.1 ..).2
  have major (z : RealWellSlice) : F z ≤ ∑ i ∈ I, W i z := by
    by_cases hz : F z=0
    · rw [hz]; exact bot_le
    obtain ⟨i,hi',hZ,hC,hrows,hheight⟩ := hF z hz
    refine le_trans ?_ (single_le_sum (f := fun i ↦ W i z) (fun _ _ ↦ bot_le) hi')
    have hmem : z ∈ realWellSliceSet (Z i) (C i) (e i) D m l l m :=
      ⟨hZ,hC,hrows.quadratic,unitSlopeWindow_mem hrows.weak_slope hrows.normal_slope⟩
    change F z ≤ (realWellSliceSet (Z i) (C i) (e i) D m l l m).indicator _ z
    rw [indicator_of_mem hmem]
    exact hheight
  have hlog : 0 ≤ Real.log τ⁻¹ := Real.log_nonneg ((one_le_inv₀ hτ).mpr hτ₁)
  have hprod : ENNReal.ofReal (4*m*l*(K*τ^3)*(2*D+2*Real.log τ⁻¹))*ENNReal.ofReal (4*l*m)=realHessianSlopeCost D B K τ := by
    rw [←ENNReal.ofReal_mul (by positivity),realHessianSlopeCost]
    congr 1; dsimp only [l,m]; ring
  apply (lintegral_mono major).trans
  rw [lintegral_finsetSum I hW]
  calc _ ≤ ∑ _i ∈ I, realHessianSlopeCost D B K τ*A := by
         apply sum_le_sum
         intro i hi'
         obtain ⟨he,hZ,hC,hvol⟩ := hi i hi'
         have H := real_well_slice_mean hZ hC he q hD hm hl hl hm hK hτ hτ₁ (R := R)
         rw [hprod,mul_assoc] at H
         exact H.trans (mul_le_mul_of_nonneg_left hvol bot_le)
       _ = _ := by simp [nsmul_eq_mul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
