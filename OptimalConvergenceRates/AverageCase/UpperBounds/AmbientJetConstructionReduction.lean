import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetFactorConstruction
import OptimalConvergenceRates.AverageCase.UpperBounds.DetectorKernelAnalyticReduction

/-!
# Ambient derivative interface for the exponent-five patch construction

The remaining local construction is stated using ordinary `iteratedFDeriv` bounds for one
Euclidean-valued ambient factor map.  The results below convert that coordinate-free jet bound
into arbitrary-plane rotation words without a factor-cardinality loss, and then invoke the
proved kernel and expectation assembly.
-/

open Finset MvPolynomial Set MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- Concrete remaining patch obligation in ordinary ambient derivatives.  The patch proof
constructs one Euclidean-valued ambient extension, and bounds its full derivative jet before
any scalarization, so the constant is independent of the number of factors. -/
def HasProjectedFactorNaturalScaleAmbientJetConstruction (n D : ℕ) : Prop :=
  ∃ A t₀ : ℝ,
    0 < A ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbientVector : (Fin n → ℝ) → EuclideanSpace ℝ (Fin N)),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ j (x : sphereSet n), g j x = gAmbientVector x.1 j) ∧
        ContDiff ℝ 24 gAmbientVector ∧
        ∀ r : ℕ, r ≤ 24 → ∀ x : sphereSet n,
          t ^ (3 * r) *
              (sphereRotationAmbientBase n r ^ r *
                ambientVectorJetNorm r gAmbientVector x.1) ^ 2 ≤ A ^ 2

/-- Ordinary ambient derivative bounds imply the natural arbitrary-plane rotation-word
contract. -/
theorem HasProjectedFactorNaturalScaleAmbientJetConstruction.toRotationJetConstruction
    {n D : ℕ} (h : HasProjectedFactorNaturalScaleAmbientJetConstruction n D) :
    HasProjectedFactorNaturalScaleRotationJetConstruction n D := by
  obtain ⟨A, t₀, hA, ht₀, ht₀one, hinput⟩ := h
  refine ⟨A, t₀, hA, ht₀, ht₀one, ?_⟩
  intro G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbientVector, hfactor, hagree, hsmooth, hjet⟩ :=
    hinput G t hunit hgood ht htupper
  let gAmbient : Fin N → (Fin n → ℝ) → ℝ := fun j x ↦ gAmbientVector x j
  have hgAmbient (j : Fin N) : ContDiff ℝ 24 (gAmbient j) := by
    dsimp [gAmbient]
    change ContDiff ℝ 24 (fun x ↦ (EuclideanSpace.proj j) (gAmbientVector x))
    exact ContDiff.continuousLinearMap_comp (EuclideanSpace.proj j) hsmooth
  have hvectorEq : finiteEuclideanVector (fun j x ↦ gAmbient j x) =
      gAmbientVector := by
    funext x
    apply (EuclideanSpace.equiv (Fin N) ℝ).injective
    funext j
    simp [gAmbient, finiteEuclideanVector_apply]
  refine ⟨N, g, gAmbient, hfactor, ?_, ?_⟩
  · intro j x
    exact hagree j x
  · refine ⟨hgAmbient, hA.le, ht, htupper.le.trans ht₀one, ?_⟩
    intro word hword x
    have hxnorm : ‖x.1‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simpa only [Real.norm_eq_abs] using
        abs_coord_le_one_of_mem_sphere x.2 i
    have hcomponent :
        spherePlaneRotationWordVectorValue word
            (finiteEuclideanVector (fun j y ↦ gAmbient j y)) x.1 =
          finiteEuclideanVector
            (fun j y ↦ spherePlaneRotationWordValue word (gAmbient j) y) x.1 :=
      spherePlaneRotationWordVectorValue_finiteEuclideanVector word gAmbient
        (fun j ↦ (hgAmbient j).of_le (by exact_mod_cast hword)) x.1
    have hsmoothWord : ContDiff ℝ word.length gAmbientVector :=
      hsmooth.of_le (by exact_mod_cast hword)
    have hrotation :=
      rotationWordVector_le_ambientJet word hsmoothWord x.1 hxnorm le_rfl
    rw [← hcomponent, hvectorEq]
    have hsquare :
        ‖spherePlaneRotationWordVectorValue word gAmbientVector x.1‖ ^ 2 ≤
          (sphereRotationAmbientBase n word.length ^ word.length *
            ambientVectorJetNorm word.length gAmbientVector x.1) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
        (pow_nonneg (sphereRotationAmbientBase_nonneg n word.length) _)
        (ambientVectorJetNorm_nonneg gAmbientVector x.1))).2 hrotation
    exact (mul_le_mul_of_nonneg_left hsquare (pow_nonneg ht.le _)).trans
      (hjet word.length hword x)

/-- The ambient-jet patch construction is enough for the deterministic projected-kernel
estimate. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleAmbientJetConstruction
    {n D : ℕ} (hn : 3 ≤ n)
    (h : HasProjectedFactorNaturalScaleAmbientJetConstruction n D) :
    HasProjectedFactorKernelEstimateExponentFive n D :=
  hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleRotationJetConstruction hn
    h.toRotationJetConstruction

/-- Raw and normalized Kostlan expected sphere-SOS errors have exponent five once the patch
construction supplies its ordinary ambient order-24 derivative estimate. -/
theorem kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleAmbientJetConstruction
    {n D : ℕ} {hn : 3 ≤ n} {hD : 2 ≤ D} {hEven : Even D}
    (h : HasProjectedFactorNaturalScaleAmbientJetConstruction n D) :
    ∃ (C : ℝ) (s₀ : ℕ), 0 < C ∧ ∀ s : ℕ, s₀ ≤ s →
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable
        (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 ∧
      (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s] ≤
        C / ((s : ℝ) + 1) ^ 5 :=
  kostlan_raw_and_normalized_meanGap_upper_five_of_naturalScaleRotationJetConstruction
    (hn := hn) (hD := hD) (hEven := hEven) h.toRotationJetConstruction

end UpperBounds
end AverageCase
end OptimalConvergenceRates
