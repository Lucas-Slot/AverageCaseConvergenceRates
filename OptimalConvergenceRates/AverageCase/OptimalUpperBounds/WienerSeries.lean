import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic

/-! The real bidisk Wiener space and its multiplication in coefficient norm.
A uniformly bounded choice on monomials extends to the entire Banach space. -/

noncomputable section

open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev CoefficientSeries (ι : Type*) : Type _ := lp (fun _ : ι ↦ ℝ) 1
abbrev BidiskWiener : Type := CoefficientSeries (ℕ × ℕ)

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem coefficient_norm_sum (f : CoefficientSeries ι) : HasSum (fun i ↦ ‖f i‖) ‖f‖ := by
  simpa using lp.hasSum_norm (p := 1) (by norm_num) f

private theorem summable_column_norm (f : CoefficientSeries ι) (V : ι → E) {C : ℝ} (hb : ∀ i, ‖V i‖ ≤ C) :
    Summable (fun i ↦ ‖f i • V i‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ show ‖f i • V i‖ ≤ ‖f i‖*C by rw [norm_smul]; gcongr; exact hb i)
    ((coefficient_norm_sum f).summable.mul_right C)

def coefficientSeriesLift (V : ι → E) (C : ℝ) (hb : ∀ i, ‖V i‖ ≤ C) : CoefficientSeries ι →L[ℝ] E :=
  LinearMap.mkContinuous {
    toFun := fun f ↦ ∑' i, f i • V i
    map_add' := fun f g ↦ by
      simp only [lp.coeFn_add,Pi.add_apply,add_smul]
      exact (summable_column_norm f V hb).of_norm.tsum_add (summable_column_norm g V hb).of_norm
    map_smul' := fun c f ↦ by
      simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      simpa only [smul_smul] using (Summable.tsum_const_smul c (summable_column_norm f V hb).of_norm) } C
    (fun f ↦ by
      apply (norm_tsum_le_tsum_norm (summable_column_norm f V hb)).trans
      rw [mul_comm]
      apply hasSum_le (g := fun i ↦ ‖f i‖*C) _ (summable_column_norm f V hb).hasSum
        ((coefficient_norm_sum f).mul_right C)
      intro i
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))

def seriesMonomial {ι : Type*} [DecidableEq ι] (i : ι) : CoefficientSeries ι := lp.single 1 i 1

@[simp] theorem norm_seriesMonomial {ι : Type*} [DecidableEq ι] (i : ι) : ‖seriesMonomial i‖ = 1 := by
  rw [seriesMonomial,lp.norm_single zero_lt_one,norm_one]

@[simp] theorem coefficientSeriesLift_monomial [DecidableEq ι] (V : ι → E) (C : ℝ)
    (hb : ∀ i, ‖V i‖ ≤ C) (i : ι) : coefficientSeriesLift V C hb (seriesMonomial i) = V i := by
  change (∑' j, (lp.single (E := fun _ : ι ↦ ℝ) 1 i (1:ℝ) j) • V j) = _
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.coeFn_single,Pi.single_eq_of_ne hj]

theorem coefficientSeriesLift_norm (V : ι → E) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖V i‖ ≤ C) :
    ‖coefficientSeriesLift V C hb‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

theorem coefficientSeries_ext [DecidableEq ι] {L T : CoefficientSeries ι →L[ℝ] E}
    (h : ∀ i, L (seriesMonomial i) = T (seriesMonomial i)) : L = T := by
  apply lp.ext_continuousLinearMap (by norm_num : (1:ENNReal) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro x
  change L (lp.single 1 i x) = T (lp.single 1 i x)
  have he : lp.single 1 i x = x • seriesMonomial i := by
    ext j
    by_cases hj : j = i
    · subst j; simp [seriesMonomial]
    · simp [seriesMonomial,lp.coeFn_single,Pi.single_eq_of_ne hj]
  rw [he,map_smul,map_smul,h]

def wienerShift (v : ℕ × ℕ) : BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift (fun i ↦ seriesMonomial (v+i)) 1 (by simp)

theorem wienerShift_norm (v : ℕ × ℕ) : ‖wienerShift v‖ ≤ 1 :=
  coefficientSeriesLift_norm _ zero_le_one _

@[simp] theorem wienerShift_monomial (v i : ℕ × ℕ) :
    wienerShift v (seriesMonomial i) = seriesMonomial (v+i) := coefficientSeriesLift_monomial .. 

def wienerMul : BidiskWiener →L[ℝ] BidiskWiener →L[ℝ] BidiskWiener :=
  coefficientSeriesLift wienerShift 1 wienerShift_norm

@[simp] theorem wienerMul_monomial (i : ℕ × ℕ) : wienerMul (seriesMonomial i) = wienerShift i :=
  coefficientSeriesLift_monomial ..

theorem wienerMul_bound (f g : BidiskWiener) : ‖wienerMul f g‖ ≤ ‖f‖*‖g‖ := by
  apply ((wienerMul f).le_opNorm g).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have H : ‖wienerMul‖ ≤ 1 := coefficientSeriesLift_norm wienerShift zero_le_one wienerShift_norm
  exact (wienerMul.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) H)

theorem wienerShift_comp (i j : ℕ × ℕ) : (wienerShift i).comp (wienerShift j) = wienerShift (i+j) := by
  apply coefficientSeries_ext
  intro k
  simp [add_assoc]

theorem wienerMul_comm (f g : BidiskWiener) : wienerMul f g = wienerMul g f := by
  have he : wienerMul = wienerMul.flip := by
    apply coefficientSeries_ext
    intro i
    apply coefficientSeries_ext
    intro j
    simp [ContinuousLinearMap.flip_apply,add_comm]
  exact congrArg (fun L : BidiskWiener →L[ℝ] BidiskWiener →L[ℝ] BidiskWiener ↦ L f g) he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
