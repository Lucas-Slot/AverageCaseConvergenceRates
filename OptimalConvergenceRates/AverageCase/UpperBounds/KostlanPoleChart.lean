import OptimalConvergenceRates.AverageCase.Kostlan.PoleJetCoordinates
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartDifferential

/-!
# Explicit Kostlan first jet at a stereographic pole

The value and chart-gradient at the centre of either stereographic chart are explicit
standard Kostlan coordinates. These identities are the algebraic input for the pole jet law.
-/

open Finset MvPolynomial MeasureTheory
open scoped ProbabilityTheory InnerProductSpace
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The north or south coordinate pole in `d + 1` ambient variables. -/
def polePoint (d : ℕ) (sign : ℝ) : Fin (d + 1) → ℝ :=
  Fin.lastCases sign (fun _ ↦ 0)

@[simp]
theorem polePoint_last (d : ℕ) (sign : ℝ) :
    polePoint d sign (Fin.last d) = sign := by
  simp [polePoint]

@[simp]
theorem polePoint_castSucc (d : ℕ) (sign : ℝ) (i : Fin d) :
    polePoint d sign i.castSucc = 0 := by
  simp [polePoint]

@[simp]
theorem stereographic_zero {d : ℕ} (sign : ℝ) :
    stereographic sign (0 : Fin d → ℝ) = polePoint d sign := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [stereographic, polePoint, chartDenominator]
  · simp [stereographic, polePoint, chartDenominator]

@[simp]
theorem stereographicDifferential_zero {d : ℕ} (sign : ℝ) (v : Fin d → ℝ) :
    stereographicDifferential sign (0 : Fin d → ℝ) v =
      Fin.lastCases 0 (fun i ↦ 2 * v i) := by
  rw [stereographicDifferential_apply_eq_tangent]
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [stereographicTangent, chartScale, chartDenominator, dot]
  · simp [stereographicTangent, chartScale, chartDenominator, dot]

/-- The finitely supported exponent vector underlying a homogeneous monomial index. -/
def monomialExponent {n D : ℕ} (a : MonomialIndex n D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (a.1 i).val)

@[simp]
theorem monomialExponent_apply {n D : ℕ} (a : MonomialIndex n D) (i : Fin n) :
    monomialExponent a i = (a.1 i).val := by
  simp [monomialExponent]

/-- The repository monomial agrees with Mathlib's sparse monomial representation. -/
theorem kostlanMonomial_eq_sparse {n D : ℕ} (a : MonomialIndex n D) :
    Kostlan.monomial a = MvPolynomial.monomial (monomialExponent a) 1 := by
  classical
  rw [Kostlan.monomial, MvPolynomial.prod_X_pow]
  congr 2
  ext i
  simp [monomialExponent]

/-- Any surviving tangent exponent makes a sparse monomial vanish at a pole. -/
theorem sparseMonomialProduct_pole_eq_zero_of_tangent
    {d : ℕ} (s : Fin (d + 1) →₀ ℕ) (sign : ℝ) (j : Fin d)
    (hj : s j.castSucc ≠ 0) :
    s.prod (fun n e ↦ polePoint d sign n ^ e) = 0 := by
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero (i := j.castSucc) ?_ ?_
  · exact Finsupp.mem_support_iff.mpr hj
  · simp [polePoint, hj]

/-- The tangent derivative at a pole selects its unique linear-last monomial. -/
theorem ambientGradient_pole_castSucc {d D : ℕ} (hD : 0 < D)
    (G : Form (d + 1) D) (sign : ℝ) (i : Fin d) :
    G.ambientGradient (polePoint d sign) i.castSucc =
      G (poleLinearIndex d D hD i) * sign ^ (D - 1) := by
  classical
  have hdiff :
      monomialExponent (poleLinearIndex d D hD i) -
          Finsupp.single i.castSucc 1 =
        Finsupp.single (Fin.last d) (D - 1) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [monomialExponent, poleLinearIndex]
    · by_cases hji : j = i
      · subst j
        simp [monomialExponent, poleLinearIndex]
      · simp [monomialExponent, poleLinearIndex, hji, Fin.castSucc_inj]
  have htarget :
      ((monomialExponent (poleLinearIndex d D hD i) i.castSucc : ℕ) : ℝ) *
        (monomialExponent (poleLinearIndex d D hD i) -
          Finsupp.single i.castSucc 1).prod
            (fun n e ↦ polePoint d sign n ^ e) = sign ^ (D - 1) := by
    rw [hdiff]
    rw [show monomialExponent (poleLinearIndex d D hD i) i.castSucc = 1 by
      simp [monomialExponent, poleLinearIndex]]
    simp only [Nat.cast_one, one_mul]
    rw [Finsupp.prod_single_index (by simp [polePoint])]
    simp [polePoint]
  have hzero (a : MonomialIndex (d + 1) D)
      (ha : a ≠ poleLinearIndex d D hD i) :
      ((monomialExponent a i.castSucc : ℕ) : ℝ) *
        (monomialExponent a - Finsupp.single i.castSucc 1).prod
          (fun n e ↦ polePoint d sign n ^ e) = 0 := by
    by_cases hai0 : monomialExponent a i.castSucc = 0
    · simp [hai0]
    · have haiNat : (a.1 i.castSucc).val ≠ 0 := by
        simpa using hai0
      have hderiv : ∃ j : Fin d,
          ((monomialExponent a - Finsupp.single i.castSucc 1 :
            Fin (d + 1) →₀ ℕ) j.castSucc) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have htangent (j : Fin d) :
            (a.1 j.castSucc).val = if j = i then 1 else 0 := by
          have hj := hnone j
          change monomialExponent a j.castSucc -
              (Finsupp.single i.castSucc 1) j.castSucc = 0 at hj
          rw [monomialExponent_apply] at hj
          by_cases hji : j = i
          · subst j
            have hpos : 0 < (a.1 i.castSucc).val := Nat.pos_of_ne_zero haiNat
            simp at hj ⊢
            omega
          · have hsingle : (Finsupp.single i.castSucc 1) j.castSucc = 0 := by
              simp [hji, Fin.castSucc_inj]
            rw [hsingle, Nat.sub_zero] at hj
            simp [hji, hj]
        have hsum : ∑ j : Fin d, (a.1 j.castSucc).val = 1 := by
          calc
            ∑ j : Fin d, (a.1 j.castSucc).val =
                ∑ j : Fin d, if j = i then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro j _hj
              exact htangent j
            _ = 1 := by simp
        have htotal := a.2
        rw [Fin.sum_univ_castSucc, hsum] at htotal
        have hlast : (a.1 (Fin.last d)).val = D - 1 := by omega
        apply ha
        apply Subtype.ext
        funext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · apply Fin.ext
          simpa only [poleLinearIndex_last] using hlast
        · apply Fin.ext
          simpa only [poleLinearIndex_castSucc] using htangent j
      rcases hderiv with ⟨j, hj⟩
      rw [sparseMonomialProduct_pole_eq_zero_of_tangent _ sign j hj]
      simp
  unfold Form.ambientGradient Form.toMvPolynomial
  simp_rw [kostlanMonomial_eq_sparse]
  simp only [map_sum, pderiv_C_mul, pderiv_monomial, eval_monomial,
    map_mul, eval_C, one_mul]
  rw [Finset.sum_eq_single (poleLinearIndex d D hD i)]
  · rw [htarget]
  · intro a _ha hne
    rw [hzero a hne]
    simp
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ _)).elim

/-- At a chart centre, each gradient component is twice its unique tangent coefficient. -/
theorem chartGradient_zero {d D : ℕ} (hD : 0 < D)
    (sign : ℝ) (G : Form (d + 1) D) (i : Fin d) :
    chartGradient sign G (0 : Fin d → ℝ) i =
      2 * G (poleLinearIndex d D hD i) * sign ^ (D - 1) := by
  unfold chartGradient dot
  rw [stereographic_zero, stereographicDifferential_zero,
    Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [ambientGradient_pole_castSucc hD]
    simp
    ring
  · intro j _hj hji
    simp [hji]
  · simp

/-- In standard Kostlan coordinates, the pole chart gradient is a scaled coordinate block. -/
theorem chartGradient_standardToForm_zero {d D : ℕ} (hD : 0 < D)
    (sign : ℝ) (z : StandardCoeff (d + 1) D) (i : Fin d) :
    chartGradient sign (standardToForm z) (0 : Fin d → ℝ) i =
      2 * Real.sqrt D * sign ^ (D - 1) * z (poleLinearIndex d D hD i) := by
  rw [chartGradient_zero hD, standardToForm_poleLinearIndex]
  ring

/-- Isometric embedding of the pole tangent-coordinate block into all Kostlan coordinates. -/
def poleGradientCoordinateEmbedding (d D : ℕ) (hD : 0 < D) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] StandardCoeff (d + 1) D :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    ⟨poleLinearIndex d D hD, poleLinearIndex_injective d D hD⟩

/-- Orthogonal projection from all standard Kostlan coordinates to the pole tangent block. -/
def poleGradientCoordinateProjection (d D : ℕ) (hD : 0 < D) :
    StandardCoeff (d + 1) D →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (poleGradientCoordinateEmbedding d D hD).toContinuousLinearMap.adjoint

@[simp]
theorem poleGradientCoordinateProjection_apply (d D : ℕ) (hD : 0 < D)
    (z : StandardCoeff (d + 1) D) (i : Fin d) :
    poleGradientCoordinateProjection d D hD z i = z (poleLinearIndex d D hD i) := by
  let E := poleGradientCoordinateEmbedding d D hD
  have h := E.toContinuousLinearMap.adjoint_inner_left
    (EuclideanSpace.single i 1) z
  simpa [poleGradientCoordinateProjection, E, poleGradientCoordinateEmbedding,
    EuclideanSpace.inner_single_right,
    LinearIsometry.piLpExtendByZero_apply_single] using h

/-- The pole tangent-coordinate block of a standard Kostlan vector is itself standard Gaussian. -/
theorem map_poleGradientCoordinateProjection_standardLaw (d D : ℕ) (hD : 0 < D) :
    (standardLaw (d + 1) D).map (poleGradientCoordinateProjection d D hD) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let E := poleGradientCoordinateEmbedding d D hD
  let P := poleGradientCoordinateProjection d D hD
  have hmean :
      ((standardLaw (d + 1) D).map P)[id] =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))[id] := by
    change (∫ x, x ∂((standardLaw (d + 1) D).map P)) =
      ∫ x, x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
    rw [P.integral_id_map ProbabilityTheory.IsGaussian.integrable_id]
    simp [standardLaw]
  have hcov :
      ProbabilityTheory.covarianceBilin ((standardLaw (d + 1) D).map P) =
        ProbabilityTheory.covarianceBilin
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    ext u v
    rw [ProbabilityTheory.covarianceBilin_map
      ProbabilityTheory.IsGaussian.memLp_two_id]
    simp only [standardLaw, ProbabilityTheory.covarianceBilin_stdGaussian,
      innerSL_apply_apply ℝ]
    change ⟪P.adjoint u, P.adjoint v⟫_ℝ = ⟪u, v⟫_ℝ
    have hPadj : P.adjoint = E.toContinuousLinearMap := by
      simp [P, E, poleGradientCoordinateProjection]
    rw [hPadj]
    exact E.inner_map_map u v
  simpa [P] using ProbabilityTheory.IsGaussian.ext hmean hcov

/-- The chart gradient at a pole is the scalar image of a standard Gaussian vector. -/
theorem map_chartGradient_standardToForm_zero (d D : ℕ) (hD : 0 < D)
    (sign : ℝ) :
    (standardLaw (d + 1) D).map
        (fun z ↦ WithLp.toLp 2 (chartGradient sign (standardToForm z) (0 : Fin d → ℝ))) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.sqrt D * sign ^ (D - 1)) • v) := by
  rw [← map_poleGradientCoordinateProjection_standardLaw d D hD]
  rw [Measure.map_map]
  · congr 1
    funext z
    ext i
    change chartGradient sign (standardToForm z) (0 : Fin d → ℝ) i =
      (2 * Real.sqrt D * sign ^ (D - 1)) *
        poleGradientCoordinateProjection d D hD z i
    rw [chartGradient_standardToForm_zero hD]
    simp
  all_goals fun_prop

/-- Under the public Kostlan law, the pole chart gradient has the same explicit scaled
standard-Gaussian distribution. -/
theorem map_chartGradient_zero_law (d D : ℕ) (hD : 0 < D) (sign : ℝ) :
    (law (d + 1) D).map
        (fun G ↦ WithLp.toLp 2 (chartGradient sign G (0 : Fin d → ℝ))) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          (2 * Real.sqrt D * sign ^ (D - 1)) • v) := by
  rw [← lawFromStandard_eq_law, lawFromStandard, Measure.map_map]
  · exact map_chartGradient_standardToForm_zero d D hD sign
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (((continuous_chartGradient (d := d) (D := D) sign).comp
        (continuous_id.prodMk continuous_const)).measurable)
  · exact measurable_standardToForm

/-- Combined value/tangent coordinate index at a pole; the last jet coordinate is the value. -/
def poleFirstJetIndex (d D : ℕ) (hD : 0 < D) :
    Fin (d + 1) → MonomialIndex (d + 1) D :=
  Fin.lastCases (poleValueIndex d D) (poleLinearIndex d D hD)

theorem poleFirstJetIndex_injective (d D : ℕ) (hD : 0 < D) :
    Function.Injective (poleFirstJetIndex d D hD) := by
  intro a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · refine Fin.lastCases (by intro _h; rfl) (fun j h ↦ ?_) b
    simp only [poleFirstJetIndex, Fin.lastCases_last, Fin.lastCases_castSucc] at h
    exact (poleValueIndex_ne_poleLinearIndex d D hD j h).elim
  · refine Fin.lastCases (fun h ↦ ?_) (fun j h ↦ ?_) b
    · simp only [poleFirstJetIndex, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (poleValueIndex_ne_poleLinearIndex d D hD i h.symm).elim
    · simp only [poleFirstJetIndex, Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (poleLinearIndex_injective d D hD h)

@[simp]
theorem poleFirstJetIndex_last (d D : ℕ) (hD : 0 < D) :
    poleFirstJetIndex d D hD (Fin.last d) = poleValueIndex d D := by
  simp [poleFirstJetIndex]

@[simp]
theorem poleFirstJetIndex_castSucc (d D : ℕ) (hD : 0 < D) (i : Fin d) :
    poleFirstJetIndex d D hD i.castSucc = poleLinearIndex d D hD i := by
  simp [poleFirstJetIndex]

/-- Isometric embedding of the value/tangent first-jet coordinates into all coefficients. -/
def poleFirstJetCoordinateEmbedding (d D : ℕ) (hD : 0 < D) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] StandardCoeff (d + 1) D :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    ⟨poleFirstJetIndex d D hD, poleFirstJetIndex_injective d D hD⟩

/-- Orthogonal projection onto the independent value/tangent first-jet coordinate block. -/
def poleFirstJetCoordinateProjection (d D : ℕ) (hD : 0 < D) :
    StandardCoeff (d + 1) D →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (poleFirstJetCoordinateEmbedding d D hD).toContinuousLinearMap.adjoint

@[simp]
theorem poleFirstJetCoordinateProjection_apply (d D : ℕ) (hD : 0 < D)
    (z : StandardCoeff (d + 1) D) (i : Fin (d + 1)) :
    poleFirstJetCoordinateProjection d D hD z i = z (poleFirstJetIndex d D hD i) := by
  let E := poleFirstJetCoordinateEmbedding d D hD
  have h := E.toContinuousLinearMap.adjoint_inner_left
    (EuclideanSpace.single i 1) z
  simpa [poleFirstJetCoordinateProjection, E, poleFirstJetCoordinateEmbedding,
    EuclideanSpace.inner_single_right,
    LinearIsometry.piLpExtendByZero_apply_single] using h

/-- The pole value/tangent coordinate block is an actual standard Gaussian vector. -/
theorem map_poleFirstJetCoordinateProjection_standardLaw (d D : ℕ) (hD : 0 < D) :
    (standardLaw (d + 1) D).map (poleFirstJetCoordinateProjection d D hD) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (d + 1))) := by
  let E := poleFirstJetCoordinateEmbedding d D hD
  let P := poleFirstJetCoordinateProjection d D hD
  have hmean :
      ((standardLaw (d + 1) D).map P)[id] =
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))[id] := by
    change (∫ x, x ∂((standardLaw (d + 1) D).map P)) =
      ∫ x, x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (d + 1))))
    rw [P.integral_id_map ProbabilityTheory.IsGaussian.integrable_id]
    simp [standardLaw]
  have hcov :
      ProbabilityTheory.covarianceBilin ((standardLaw (d + 1) D).map P) =
        ProbabilityTheory.covarianceBilin
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext u v
    rw [ProbabilityTheory.covarianceBilin_map
      ProbabilityTheory.IsGaussian.memLp_two_id]
    simp only [standardLaw, ProbabilityTheory.covarianceBilin_stdGaussian,
      innerSL_apply_apply ℝ]
    change ⟪P.adjoint u, P.adjoint v⟫_ℝ = ⟪u, v⟫_ℝ
    have hPadj : P.adjoint = E.toContinuousLinearMap := by
      simp [P, E, poleFirstJetCoordinateProjection]
    rw [hPadj]
    exact E.inner_map_map u v
  simpa [P] using ProbabilityTheory.IsGaussian.ext hmean hcov

@[simp]
theorem monomialExponent_poleValueIndex (d D : ℕ) :
    monomialExponent (poleValueIndex d D) = Finsupp.single (Fin.last d) D := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp [monomialExponent, poleValueIndex]
  · simp [monomialExponent, poleValueIndex]

/-- Evaluation at a pole selects the pure last-coordinate coefficient. -/
theorem eval_polePoint {d D : ℕ} (G : Form (d + 1) D) (sign : ℝ) :
    G.eval (polePoint d sign) = G (poleValueIndex d D) * sign ^ D := by
  classical
  have htarget :
      (monomialExponent (poleValueIndex d D)).prod
          (fun n e ↦ polePoint d sign n ^ e) = sign ^ D := by
    rw [monomialExponent_poleValueIndex]
    rw [Finsupp.prod_single_index (by simp [polePoint])]
    simp [polePoint]
  have hzero (a : MonomialIndex (d + 1) D)
      (ha : a ≠ poleValueIndex d D) :
      (monomialExponent a).prod (fun n e ↦ polePoint d sign n ^ e) = 0 := by
    have htangent : ∃ j : Fin d, monomialExponent a j.castSucc ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have htangentZero (j : Fin d) : (a.1 j.castSucc).val = 0 := by
        simpa using hnone j
      have hsum : ∑ j : Fin d, (a.1 j.castSucc).val = 0 := by
        apply Finset.sum_eq_zero
        intro j _hj
        exact htangentZero j
      have htotal := a.2
      rw [Fin.sum_univ_castSucc, hsum, zero_add] at htotal
      apply ha
      apply Subtype.ext
      funext k
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · apply Fin.ext
        simpa only [poleValueIndex_last] using htotal
      · apply Fin.ext
        simpa only [poleValueIndex_castSucc] using htangentZero j
    rcases htangent with ⟨j, hj⟩
    exact sparseMonomialProduct_pole_eq_zero_of_tangent _ sign j hj
  unfold Form.eval Form.toMvPolynomial
  simp_rw [kostlanMonomial_eq_sparse]
  simp only [map_sum, map_mul, eval_C, eval_monomial, one_mul]
  rw [Finset.sum_eq_single (poleValueIndex d D)]
  · rw [htarget]
  · intro a _ha hne
    rw [hzero a hne]
    simp
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ _)).elim

/-- In standard coordinates, pole evaluation is exactly the independent value coordinate. -/
theorem eval_standardToForm_polePoint {d D : ℕ}
    (z : StandardCoeff (d + 1) D) (sign : ℝ) :
    (standardToForm z).eval (polePoint d sign) =
      z (poleValueIndex d D) * sign ^ D := by
  rw [eval_polePoint, standardToForm_poleValueIndex]

@[simp]
theorem chartEvaluation_standardToForm_zero {d D : ℕ}
    (z : StandardCoeff (d + 1) D) (sign : ℝ) :
    chartEvaluation sign (standardToForm z) (0 : Fin d → ℝ) =
      z (poleValueIndex d D) * sign ^ D := by
  rw [chartEvaluation, stereographic_zero, eval_standardToForm_polePoint]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
