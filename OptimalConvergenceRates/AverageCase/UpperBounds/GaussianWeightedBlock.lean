import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimalConvergenceRates.AverageCase.UpperBounds.GaussianCoordinateBlock

/-!
# Polynomially weighted Gaussian coordinate small balls

The coordinate-block estimate remains of order eta to the block dimension when multiplied
by any fixed polynomial in the ambient Euclidean norm.
-/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι]
    (x : ι → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff).2
  constructor
  · exact sum_nonneg fun _ _ ↦ abs_nonneg _
  · simpa [Real.norm_eq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := (Finset.univ : Finset ι)) (f := fun i ↦ |x i|)
        (fun _ _ ↦ abs_nonneg _))

theorem norm_sub_zeroCoordinates_le_card_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    {x : ι → ℝ} (hx : x ∈ coordinateBoxOn s r) :
    ‖(WithLp.toLp 2 (x - zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ ≤
      (s.card : ℝ) * r := by
  calc
    ‖(WithLp.toLp 2 (x - zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ ≤
        ∑ i, |x i - zeroCoordinates s x i| :=
      euclidean_norm_le_sum_abs _
    _ ≤ ∑ i, if i ∈ s then r else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · simp only [hi, if_true]
        have hxi : |x i| ≤ r := hx ⟨i, hi⟩
        simpa [zeroCoordinates, Function.updateFinset, hi] using hxi
      · simp [zeroCoordinates, Function.updateFinset, hi, sq_nonneg]
    _ = (s.card : ℝ) * r := by
      simp [Finset.sum_ite, mul_comm]

theorem norm_le_zeroCoordinates_add_card_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    {x : ι → ℝ} (hx : x ∈ coordinateBoxOn s r) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ≤
      ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ +
        (s.card : ℝ) * r := by
  calc
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ =
        ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι) +
          WithLp.toLp 2 (x - zeroCoordinates s x)‖ := by
      congr 1
      ext i
      simp
    _ ≤ ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ +
        ‖(WithLp.toLp 2 (x - zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ :=
      norm_add_le _ _
    _ ≤ ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ +
        (s.card : ℝ) * r := by
      gcongr
      exact norm_sub_zeroCoordinates_le_card_mul s hr hx

theorem gaussianProduct_lintegral_one_add_norm_pow_lt_top
    (ι : Type*) [Fintype ι] (m : ℕ) :
    (∫⁻ x : ι → ℝ,
      ENNReal.ofReal ((1 +
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
      ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)) < ⊤ := by
  let ν := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)
  have hpow : Integrable
      (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ m) ν :=
    (ProbabilityTheory.IsGaussian.memLp_id ν m (by simp)).integrable_norm_pow'
  have hdom : Integrable
      (fun z : EuclideanSpace ℝ ι ↦ (1 + ‖z‖) ^ m) ν := by
    apply Integrable.mono'
      ((integrable_const (μ := ν) (1 : ℝ)).add hpow |>.const_mul
        (2 ^ (m - 1) : ℝ))
    · fun_prop
    · filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by positivity) _)]
      change (1 + ‖z‖) ^ m ≤ 2 ^ (m - 1) * (1 + ‖z‖ ^ m)
      simpa only [one_pow] using add_pow_le (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg z) m
  have hsource : Integrable
      (fun x : ι → ℝ ↦ (1 +
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
      (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) := by
    dsimp [ν] at hdom
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian] at hdom
    exact (integrable_map_measure hdom.aestronglyMeasurable
      (by fun_prop : AEMeasurable
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
        (Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1))).mp hdom
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ pow_nonneg (by positivity) m)).mp
      hsource.hasFiniteIntegral

/-- Polynomially weighted small-ball estimate for an injectively indexed independent
Gaussian coordinate block. -/
theorem exists_gaussianProduct_weighted_block_smallBall
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (idx : Fin d → ι) (hidx : Function.Injective idx)
    (m : ℕ) {sigma : ℝ} (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
      (∫⁻ x : ι → ℝ,
        if Kostlan.euclideanNorm (fun a ↦ sigma * x (idx a)) < eta then
          ENNReal.ofReal ((1 +
            ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
        else 0
        ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)) ≤
      ENNReal.ofReal (C * eta ^ d) := by
  let s : Finset ι := Finset.univ.image idx
  let A : ℝ := 1 + (s.card : ℝ) / sigma
  let g : (ι → ℝ) → ENNReal := fun x ↦
    ENNReal.ofReal (A ^ m *
      (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
  let J : ENNReal := ∫⁻ x : ι → ℝ, g (zeroCoordinates s x)
    ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)
  have hA : 0 < A := by
    unfold A
    positivity
  have hJtop : J < ⊤ := by
    have hzeroNorm (x : ι → ℝ) :
        ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)‖ ≤
          ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ s
      · simp [zeroCoordinates, Function.updateFinset, hi, sq_nonneg]
      · simp [zeroCoordinates, Function.updateFinset, hi, sq_nonneg]
    calc
      J ≤ ENNReal.ofReal (A ^ m) *
          ∫⁻ x : ι → ℝ,
            ENNReal.ofReal ((1 +
              ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
            ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) := by
        unfold J g
        rw [← lintegral_const_mul _ (by fun_prop)]
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (A ^ m *
          (1 + ‖(WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)‖) ^ m) ≤
          ENNReal.ofReal (A ^ m) * ENNReal.ofReal
            ((1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
        rw [← ENNReal.ofReal_mul (pow_nonneg hA.le m)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        exact hzeroNorm x
      _ < ⊤ := ENNReal.mul_lt_top (by simp)
        (gaussianProduct_lintegral_one_add_norm_pow_lt_top ι m)
  let C : ℝ := (2 / sigma) ^ d * (J.toReal + 1)
  refine ⟨C, ?_, ?_⟩
  · unfold C
    positivity
  intro eta heta heta_one
  have heta0 : 0 ≤ eta := heta.le
  have hr : 0 ≤ eta / sigma := div_nonneg heta0 hsigma.le
  let f : (ι → ℝ) → ENNReal := fun x ↦
    if Kostlan.euclideanNorm (fun a ↦ sigma * x (idx a)) < eta then
      ENNReal.ofReal ((1 +
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ m)
    else 0
  have hf : Measurable f := by
    unfold f
    apply Measurable.ite
    · have hm : Measurable (fun x : ι → ℝ ↦
          (fun a : Fin d ↦ sigma * x (idx a))) := by fun_prop
      have hnorm : Measurable (fun x : ι → ℝ ↦
          Kostlan.euclideanNorm (fun a ↦ sigma * x (idx a))) := by
        unfold Kostlan.euclideanNorm
        fun_prop
      exact measurableSet_lt hnorm measurable_const
    · fun_prop
    · fun_prop
  have hg : Measurable g := by
    unfold g A
    fun_prop
  have hpoint (x : ι → ℝ) : f x ≤
      (coordinateBoxOn s (eta / sigma)).indicator
        (fun x ↦ g (zeroCoordinates s x)) x := by
    by_cases hevent :
        Kostlan.euclideanNorm (fun a ↦ sigma * x (idx a)) < eta
    · have hbox : x ∈ coordinateBoxOn s (eta / sigma) := by
        intro i
        rcases Finset.mem_image.mp i.property with ⟨a, _ha, hai⟩
        change |x (i : ι)| ≤ eta / sigma
        rw [← hai]
        have hcoord := abs_apply_le_of_euclideanNorm_le
          (le_of_lt hevent) a
        rw [abs_mul, abs_of_pos hsigma] at hcoord
        exact (le_div_iff₀ hsigma).2 (by simpa [mul_comm] using hcoord)
      rw [Set.indicator_of_mem hbox]
      dsimp [f, g]
      rw [if_pos hevent]
      apply ENNReal.ofReal_le_ofReal
      have hnorm := norm_le_zeroCoordinates_add_card_mul s hr hbox
      have hcr : (s.card : ℝ) * (eta / sigma) ≤ (s.card : ℝ) / sigma := by
        calc
          (s.card : ℝ) * (eta / sigma) = ((s.card : ℝ) / sigma) * eta := by ring
          _ ≤ ((s.card : ℝ) / sigma) * 1 := by gcongr
          _ = (s.card : ℝ) / sigma := by ring
      have hone :
          1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ≤
            A * (1 + ‖(WithLp.toLp 2 (zeroCoordinates s x) :
              EuclideanSpace ℝ ι)‖) := by
        unfold A
        have hc : 0 ≤ (s.card : ℝ) / sigma := by positivity
        nlinarith [norm_nonneg
          (WithLp.toLp 2 (zeroCoordinates s x) : EuclideanSpace ℝ ι)]
      have hp := pow_le_pow_left₀ (by positivity) hone m
      rw [← mul_pow]
      exact hp
    · unfold f
      rw [if_neg hevent]
      exact bot_le
  have hraw := gaussianProduct_lintegral_le_coordinateBox s hr hf hg hpoint
  change (∫⁻ x : ι → ℝ, f x
      ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)) ≤ _
  calc
    (∫⁻ x : ι → ℝ, f x
        ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1)) ≤
        ENNReal.ofReal ((2 * (eta / sigma)) ^ s.card) * J := hraw
    _ ≤ ENNReal.ofReal ((2 * (eta / sigma)) ^ s.card) *
        ENNReal.ofReal (J.toReal + 1) := by
      gcongr
      calc
        J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hJtop.ne).symm
        _ ≤ ENNReal.ofReal (J.toReal + 1) :=
          ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (C * eta ^ d) := by
      have hcard : s.card = d := by
        unfold s
        rw [Finset.card_image_of_injective Finset.univ hidx, Finset.card_univ,
          Fintype.card_fin]
      rw [hcard, ← ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (by norm_num) hr) d)]
      congr 1
      unfold C
      field_simp [ne_of_gt hsigma]
      ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
