import Mathlib.Topology.Maps.Proper.Basic
import OptimalConvergenceRates.AverageCase.UpperBounds.CriticalHessian

/-!
# Topology of small critical-Hessian events

The unit tangent-witness space is compact, and the first- and second-jet maps are jointly
continuous in the polynomial coefficients and witnesses. Consequently the raw bad event is
closed, while its Bombieri--Weyl-normalized version is Borel measurable.
-/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds
open Kostlan

theorem continuous_dot {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ dot p.1 p.2) := by
  unfold dot
  fun_prop

theorem continuous_euclideanNorm {n : ℕ} :
    Continuous (fun x : Fin n → ℝ ↦ euclideanNorm x) := by
  unfold euclideanNorm
  fun_prop

theorem continuous_tangentProject {n : ℕ} :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ tangentProject p.1 p.2) := by
  unfold tangentProject dot
  fun_prop

theorem continuous_ambientGradient {n D : ℕ} : Continuous
    (fun p : Form n D × (Fin n → ℝ) ↦ p.1.ambientGradient p.2) := by
  rw [show (fun p : Form n D × (Fin n → ℝ) ↦ p.1.ambientGradient p.2) =
      (fun p i ↦ ∑ a, p.1 a *
        MvPolynomial.eval p.2 (pderiv i (Kostlan.monomial a))) by
    funext p i
    simp [Form.ambientGradient, Form.toMvPolynomial]]
  apply continuous_pi
  intro i
  exact continuous_finsetSum Finset.univ fun a _ ↦
    ((continuous_apply a).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval (pderiv i (Kostlan.monomial a))).comp continuous_snd)

theorem continuous_ambientHessian {n D : ℕ} : Continuous
    (fun p : Form n D × (Fin n → ℝ) ↦ p.1.ambientHessian p.2) := by
  rw [show (fun p : Form n D × (Fin n → ℝ) ↦ p.1.ambientHessian p.2) =
      (fun p i j ↦ ∑ a, p.1 a *
        MvPolynomial.eval p.2 (pderiv j (pderiv i (Kostlan.monomial a)))) by
    funext p i j
    simp [Form.ambientHessian, Form.toMvPolynomial]]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_finsetSum Finset.univ fun a _ ↦
    ((continuous_apply a).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval
        (pderiv j (pderiv i (Kostlan.monomial a)))).comp continuous_snd)

theorem continuous_sphereGradient {n D : ℕ} : Continuous
    (fun p : Form n D × (Fin n → ℝ) ↦ p.1.sphereGradient p.2) := by
  have hgrad := continuous_ambientGradient (n := n) (D := D)
  have hdot : Continuous (fun p : Form n D × (Fin n → ℝ) ↦
      dot p.2 (p.1.ambientGradient p.2)) :=
    continuous_dot.comp (continuous_snd.prodMk hgrad)
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp hgrad).sub
    (hdot.mul ((continuous_apply i).comp continuous_snd))

theorem continuous_tangentHessianApply {n D : ℕ} : Continuous
    (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      p.1.1.tangentHessianApply p.1.2 p.2) := by
  let base : ((Form n D × (Fin n → ℝ)) × (Fin n → ℝ)) →
      Form n D × (Fin n → ℝ) := fun p ↦ p.1
  let xv : ((Form n D × (Fin n → ℝ)) × (Fin n → ℝ)) →
      (Fin n → ℝ) × (Fin n → ℝ) := fun p ↦ (p.1.2, p.2)
  have hbase : Continuous base := continuous_fst
  have hxv : Continuous xv := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hH : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      p.1.1.ambientHessian p.1.2) := continuous_ambientHessian.comp hbase
  have hgrad : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      p.1.1.ambientGradient p.1.2) := continuous_ambientGradient.comp hbase
  have hrad : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      dot p.1.2 (p.1.1.ambientGradient p.1.2)) :=
    continuous_dot.comp ((continuous_snd.comp continuous_fst).prodMk hgrad)
  have hw : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      tangentProject p.1.2 p.2) := continuous_tangentProject.comp hxv
  let y : ((Form n D × (Fin n → ℝ)) × (Fin n → ℝ)) → (Fin n → ℝ) :=
    fun p i ↦ ∑ j,
      (p.1.1.ambientHessian p.1.2 i j -
        if i = j then dot p.1.2 (p.1.1.ambientGradient p.1.2) else 0) *
          tangentProject p.1.2 p.2 j
  have hy : Continuous y := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum Finset.univ fun j _ ↦ by
      have hHij : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
          p.1.1.ambientHessian p.1.2 i j) := by
        change Continuous ((fun q : Fin n → ℝ ↦ q j) ∘
          (fun q : Fin n → Fin n → ℝ ↦ q i) ∘
            (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1.1.ambientHessian p.1.2))
        exact (continuous_apply j).comp ((continuous_apply i).comp hH)
      have hwj : Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
          tangentProject p.1.2 p.2 j) := by
        change Continuous ((fun q : Fin n → ℝ ↦ q j) ∘
          (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦ tangentProject p.1.2 p.2))
        exact (continuous_apply j).comp hw
      by_cases hij : i = j
      · subst j
        simp only [ite_eq_left]
        change Continuous (((fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
            p.1.1.ambientHessian p.1.2 i i) -
          (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
            dot p.1.2 (p.1.1.ambientGradient p.1.2))) *
          (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
            tangentProject p.1.2 p.2 i))
        exact (hHij.sub hrad).mul hwj
      · simp only [hij, ite_false, sub_zero]
        change Continuous ((fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
            p.1.1.ambientHessian p.1.2 i j) *
          (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
            tangentProject p.1.2 p.2 j))
        exact hHij.mul hwj
  change Continuous (fun p : (Form n D × (Fin n → ℝ)) × (Fin n → ℝ) ↦
    tangentProject p.1.2 (y p))
  exact continuous_tangentProject.comp ((continuous_snd.comp continuous_fst).prodMk hy)


/-- Compact pairs of orthonormal ambient witnesses used in the small-Hessian event. -/
def criticalWitnessSet (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {w | euclideanNorm w.1 = 1 ∧ euclideanNorm w.2 = 1 ∧ dot w.1 w.2 = 0}

theorem norm_le_one_of_euclideanNorm_eq_one {n : ℕ} {x : Fin n → ℝ}
    (hx : euclideanNorm x = 1) : ‖x‖ ≤ 1 := by
  have hsum_nonneg : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ∑ i, x i ^ 2 = 1 := by
    have hsqrt := Real.sq_sqrt hsum_nonneg
    unfold euclideanNorm at hx
    rw [hx] at hsqrt
    nlinarith
  rw [Pi.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _hi
  change ‖x i‖ ≤ 1
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, one_pow]
  calc
    x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    _ = 1 := hsum

theorem criticalWitnessSet_isClosed (n : ℕ) : IsClosed (criticalWitnessSet n) := by
  exact (isClosed_eq (continuous_euclideanNorm.comp continuous_fst) continuous_const).inter
    ((isClosed_eq (continuous_euclideanNorm.comp continuous_snd) continuous_const).inter
      (isClosed_eq continuous_dot continuous_const))

theorem criticalWitnessSet_isBounded (n : ℕ) :
    Bornology.IsBounded (criticalWitnessSet n) := by
  rw [Metric.isBounded_iff_subset_ball (0 : (Fin n → ℝ) × (Fin n → ℝ))]
  refine ⟨2, ?_⟩
  intro w hw
  have hx : ‖w.1‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hw.1
  have hv : ‖w.2‖ ≤ 1 := norm_le_one_of_euclideanNorm_eq_one hw.2.1
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  simp only [max_lt_iff]
  constructor <;> linarith

theorem criticalWitnessSet_isCompact (n : ℕ) : IsCompact (criticalWitnessSet n) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨criticalWitnessSet_isClosed n, criticalWitnessSet_isBounded n⟩

/-- The closed incidence set before projecting away the compact witness pair. -/
def smallCriticalHessianIncidence (n D : ℕ) (eps : ℝ) :
    Set (Form n D × criticalWitnessSet n) :=
  {p | p.1.sphereGradient p.2.1.1 = 0 ∧
    euclideanNorm (p.1.tangentHessianApply p.2.1.1 p.2.1.2) ≤ eps}


/-- The analytic incidence conditions on unrestricted ambient witness pairs. -/
def ambientSmallCriticalHessianIncidence (n D : ℕ) (eps : ℝ) :
    Set (Form n D × ((Fin n → ℝ) × (Fin n → ℝ))) :=
  {p | p.1.sphereGradient p.2.1 = 0 ∧
    euclideanNorm (p.1.tangentHessianApply p.2.1 p.2.2) ≤ eps}

theorem ambientSmallCriticalHessianIncidence_isClosed (n D : ℕ) (eps : ℝ) :
    IsClosed (ambientSmallCriticalHessianIncidence n D eps) := by
  have hx : Continuous
      (fun p : Form n D × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ p.2.1) := by fun_prop
  have hv : Continuous
      (fun p : Form n D × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ p.2.2) := by fun_prop
  have hgrad := continuous_sphereGradient.comp (continuous_fst.prodMk hx)
  have hhess := continuous_tangentHessianApply.comp ((continuous_fst.prodMk hx).prodMk hv)
  exact (isClosed_eq hgrad continuous_const).inter
    (isClosed_le (continuous_euclideanNorm.comp hhess) continuous_const)

theorem smallCriticalHessianIncidence_isClosed (n D : ℕ) (eps : ℝ) :
    IsClosed (smallCriticalHessianIncidence n D eps) := by
  have hmap : Continuous
      (fun p : Form n D × criticalWitnessSet n ↦
        (p.1, (p.2.1.1, p.2.1.2))) := by fun_prop
  change IsClosed
    ((fun p : Form n D × criticalWitnessSet n ↦ (p.1, (p.2.1.1, p.2.1.2))) ⁻¹'
      ambientSmallCriticalHessianIncidence n D eps)
  exact (ambientSmallCriticalHessianIncidence_isClosed n D eps).preimage hmap


/-- The raw small-critical-Hessian event is closed because its witness space is compact. -/
theorem isClosed_rawSmallHessianEvent (n D : ℕ) (eps : ℝ) :
    IsClosed (rawSmallHessianEvent n D eps) := by
  let _ : CompactSpace (criticalWitnessSet n) :=
    isCompact_iff_compactSpace.mp (criticalWitnessSet_isCompact n)
  have hproj : IsClosed
      (Prod.fst '' smallCriticalHessianIncidence n D eps) :=
    isClosedMap_fst_of_compactSpace _ (smallCriticalHessianIncidence_isClosed n D eps)
  rw [show rawSmallHessianEvent n D eps =
      Prod.fst '' smallCriticalHessianIncidence n D eps by
    ext G
    constructor
    · rintro ⟨x, v, hx, hv, hxv, hgrad, hhess⟩
      refine ⟨⟨G, ⟨(x, v), hx, hv, hxv⟩⟩, ⟨hgrad, hhess⟩, rfl⟩
    · rintro ⟨⟨G', w⟩, hw, hG'⟩
      change G' = G at hG'
      subst G'
      exact ⟨w.1.1, w.1.2, w.2.1, w.2.2.1, w.2.2.2, hw.1, hw.2⟩]
  exact hproj

theorem measurableSet_rawSmallHessianEvent (n D : ℕ) (eps : ℝ) :
    MeasurableSet (rawSmallHessianEvent n D eps) :=
  (isClosed_rawSmallHessianEvent n D eps).measurableSet



/-- The normalized event is Borel despite the totalized normalization at the zero form. -/
theorem measurableSet_normalizedSmallHessianEvent (n D : ℕ) (eps : ℝ) :
    MeasurableSet (normalizedSmallHessianEvent n D eps) := by
  change MeasurableSet
    ({G : Form n D | G.bwNorm = 0} ∪
      Form.bwNormalize ⁻¹' rawSmallHessianEvent n D eps)
  exact (isClosed_eq Form.continuous_bwNorm continuous_const).measurableSet.union
    ((measurableSet_rawSmallHessianEvent n D eps).preimage Form.measurable_bwNormalize)


end OptimalConvergenceRates.AverageCase.UpperBounds
