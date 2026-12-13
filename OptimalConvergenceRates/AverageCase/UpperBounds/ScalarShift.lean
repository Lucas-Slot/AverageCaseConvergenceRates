import Mathlib.Analysis.Matrix.Spectrum
import OptimalConvergenceRates.AverageCase.UpperBounds.RegularZeroDetector

/-!
Scalar-shift estimates for the tangent-Hessian Gaussian block.
-/

open Matrix MeasureTheory Set
open scoped ENNReal NNReal Real

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- A matrix has a unit direction stretched by at most `u`. This avoids selecting a least
singular vector. -/
def HasSmallStretch {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : ℝ) : Prop :=
  ∃ v : Fin d → ℝ, Kostlan.euclideanNorm v = 1 ∧
    Kostlan.euclideanNorm (M.mulVec v) ≤ u

/-- The standard Gaussian density is bounded by one. This deliberately uses a non-optimal
constant, which is enough for every scalar-shift estimate below. -/
lemma standardGaussianPDF_le_one (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x ≤ 1 := by
  rw [ProbabilityTheory.gaussianPDFReal]
  have hsqrt : 1 ≤ √(2 * π * (1 : ℝ≥0)) := by
    rw [show ((1 : ℝ≥0) : ℝ) = 1 by rfl, mul_one]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  have hinv : (√(2 * π * (1 : ℝ≥0)))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    exact hsqrt
  have hexp : rexp (-((x - 0) ^ 2) / (2 * (1 : ℝ≥0))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
    nlinarith [sq_nonneg x]
  calc
    (√(2 * π * (1 : ℝ≥0)))⁻¹ * rexp (-((x - 0) ^ 2) / (2 * (1 : ℝ≥0)))
        ≤ 1 * 1 := mul_le_mul hinv hexp (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- A standard Gaussian interval has probability at most its length. -/
lemma standardGaussian_Icc_le (a b : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Icc a b) ≤ max (b - a) 0 := by
  rw [Measure.real, ProbabilityTheory.gaussianReal_apply_eq_integral 0
    (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [ENNReal.toReal_ofReal]
  · calc
      ∫ x in Icc a b, ProbabilityTheory.gaussianPDFReal 0 1 x
          ≤ ∫ _x in Icc a b, (1 : ℝ) := by
        exact MeasureTheory.setIntegral_mono_on
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
          fun x _ ↦ standardGaussianPDF_le_one x
      _ = max (b - a) 0 := by simp
  · exact integral_nonneg_of_ae
      (ae_of_all _ fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)

/-- A finite collection of scalar windows around arbitrary centers has the expected linear
small-radius Gaussian bound. -/
theorem standardGaussian_spectralWindow_le {d : ℕ} (a : Fin d → ℝ)
    {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1).real {z | ∃ i, |a i - c * z| ≤ u} ≤
      d * (2 * u / c) := by
  let I : Fin d → Set ℝ := fun i ↦ Icc ((a i - u) / c) ((a i + u) / c)
  have hsubset : {z | ∃ i, |a i - c * z| ≤ u} ⊆ ⋃ i, I i := by
    intro z hz
    obtain ⟨i, hi⟩ := hz
    rw [abs_le] at hi
    refine mem_iUnion.mpr ⟨i, ?_⟩
    constructor
    · rw [div_le_iff₀ hc]
      linarith
    · rw [le_div_iff₀ hc]
      linarith
  have hinterval (i : Fin d) :
      (ProbabilityTheory.gaussianReal 0 1).real (I i) ≤ 2 * u / c := by
    apply (standardGaussian_Icc_le _ _).trans_eq
    have hdiff : (a i + u) / c - (a i - u) / c = 2 * u / c := by
      field_simp
      ring
    rw [hdiff, max_eq_left]
    exact div_nonneg (mul_nonneg (by norm_num) hu) hc.le
  calc
    (ProbabilityTheory.gaussianReal 0 1).real {z | ∃ i, |a i - c * z| ≤ u}
        ≤ (ProbabilityTheory.gaussianReal 0 1).real (⋃ i, I i) := measureReal_mono hsubset
    _ ≤ ∑ i, (ProbabilityTheory.gaussianReal 0 1).real (I i) :=
      measureReal_iUnion_fintype_le I
    _ ≤ ∑ _i : Fin d, (2 * u / c) := Finset.sum_le_sum fun i _ ↦ hinterval i
    _ = d * (2 * u / c) := by simp

/-- Spectral version of a small shifted singular value. For a Hermitian matrix the entries of
`hM.eigenvalues` are real, so this is a finite union of scalar intervals. -/
def HasSmallShiftedEigenvalue {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (c z u : ℝ) : Prop :=
  ∃ i, |hM.eigenvalues i - c * z| ≤ u

/-- The scalar Gaussian estimate for the spectral event; no matrix-size-dependent random-matrix
theory is needed. -/
theorem smallShiftedEigenvalue_probability_le {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (ProbabilityTheory.gaussianReal 0 1).real
        {z | HasSmallShiftedEigenvalue hM c z u} ≤ d * (2 * u / c) := by
  exact standardGaussian_spectralWindow_le hM.eigenvalues hc hu

/-- The remaining deterministic spectral-theorem step: a small stretch of a Hermitian scalar
shift produces a shifted eigenvalue in the same window. It is isolated from the now-proved
one-dimensional Gaussian estimate. -/
def HasSmallStretchSpectralReduction (d : ℕ) : Prop :=
  ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) (c z u : ℝ),
    HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u →
      HasSmallShiftedEigenvalue hM c z u

/-- The exact scalar Gaussian estimate required downstream. The determinant-weighted part is
kept separate from its unweighted linear-tail companion. -/
def HasScalarShiftEstimate (d : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Matrix (Fin d) (Fin d) ℝ), M.IsHermitian →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        (ProbabilityTheory.gaussianReal 0 1).real
            {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u} ≤ C * u

/-- The scalar-shift estimate follows from the deterministic spectral reduction and the proved
finite-union Gaussian bound. -/
theorem hasScalarShiftEstimate_of_spectralReduction {d : ℕ}
    (hred : HasSmallStretchSpectralReduction d) : HasScalarShiftEstimate d := by
  intro c hc
  refine ⟨2 * (d + 1) / c, by positivity, ?_⟩
  intro M hM u hu _hu_one
  calc
    (ProbabilityTheory.gaussianReal 0 1).real
          {z | HasSmallStretch (M - (c * z) • (1 : Matrix (Fin d) (Fin d) ℝ)) u}
        ≤ (ProbabilityTheory.gaussianReal 0 1).real
          {z | HasSmallShiftedEigenvalue hM c z u} := by
            exact measureReal_mono (fun z hz ↦ hred M hM c z u hz) (measure_ne_top _ _)
    _ ≤ d * (2 * u / c) := smallShiftedEigenvalue_probability_le hM hc hu.le
    _ ≤ (2 * (d + 1) / c) * u := by
      rw [show (d : ℝ) * (2 * u / c) = (2 * d / c) * u by ring]
      apply mul_le_mul_of_nonneg_right _ hu.le
      apply div_le_div_of_nonneg_right _ hc.le
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
