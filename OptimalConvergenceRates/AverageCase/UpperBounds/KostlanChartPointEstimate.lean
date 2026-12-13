import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartIntegral
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetectorMeasurable

/-!
# Pointwise weighted Kostlan chart estimate

At a fixed chart point, the gradient is an independent Gaussian coordinate block.  After
freezing all other coordinates, the pole-value coordinate shifts the Hessian by a scalar
multiple of the identity.  The determinant-weighted small-stretch estimate in that scalar
coordinate and a polynomial Gaussian moment give the required eta^d eps^2 bound.
-/

open Finset Function Matrix MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The coefficient-norm-weighted point integrand occurring inside one chart detector. -/
def weightedChartPoint {d D : ℕ} (q : ℕ) (sign : ℝ)
    (eta eps : ℝ) (u : Fin d → ℝ) (G : Form (d + 1) D) : ENNReal :=
  ENNReal.ofReal (G.bwNorm ^ q) *
    if euclideanNorm (chartGradient sign G u) < eta ∧
        chartMinStretch sign G u < 8 * eps then
      ENNReal.ofReal (chartJacobian sign G u)
    else 0

theorem measurable_weightedChartPoint {d D q : ℕ} (sign eta eps : ℝ)
    (u : Fin d → ℝ) :
    Measurable (weightedChartPoint (D := D) q sign eta eps u) := by
  unfold weightedChartPoint
  apply (ENNReal.measurable_ofReal.comp (Form.measurable_bwNorm.pow_const q)).mul
  apply Measurable.ite
  · exact (measurableSet_lt
      ((continuous_euclideanNorm.comp
        ((continuous_chartGradient sign).comp
          (continuous_id.prodMk continuous_const))).measurable)
      measurable_const).inter
      (measurableSet_lt
        ((continuous_chartMinStretch sign).comp
          (continuous_id.prodMk continuous_const) |>.measurable)
        measurable_const)
  · exact ENNReal.measurable_ofReal.comp
      ((continuous_chartJacobian sign).comp
        (continuous_id.prodMk continuous_const) |>.measurable)
  · exact measurable_const

@[simp]
theorem zeroCoordinates_singleton_apply_self {ι : Type*} [DecidableEq ι]
    (i : ι) (x : ι → ℝ) :
    zeroCoordinates {i} x i = 0 := by
  simp [zeroCoordinates, Function.updateFinset]

@[simp]
theorem zeroCoordinates_singleton_apply_ne {ι : Type*} [DecidableEq ι]
    {i j : ι} (h : j ≠ i) (x : ι → ℝ) :
    zeroCoordinates {i} x j = x j := by
  simp [zeroCoordinates, Function.updateFinset, h]

theorem removePoleValue_toLp_eq_zeroCoordinates {d D : ℕ}
    (x : MonomialIndex (d + 1) D → ℝ) :
    removePoleValue (WithLp.toLp 2 x) =
      WithLp.toLp 2 (zeroCoordinates {poleValueIndex d D} x) := by
  rw [removePoleValue_eq_update_zero]
  congr 1
  funext i
  by_cases hi : i = poleValueIndex d D
  · subst i
    simp
  · simp [zeroCoordinates, Function.updateFinset, hi]

@[simp]
theorem tangentCoordinates_update_value {d D : ℕ} (hD : 0 < D)
    (x : MonomialIndex (d + 1) D → ℝ) (r : ℝ) :
    (fun a ↦ (Function.update x (poleValueIndex d D) r)
      (poleLinearIndex d D hD a)) =
      fun a ↦ x (poleLinearIndex d D hD a) := by
  funext a
  simp [Function.update, (poleValueIndex_ne_poleLinearIndex d D hD a).symm]

@[simp]
theorem zeroValueCoordinates_update {d D : ℕ}
    (x : MonomialIndex (d + 1) D → ℝ) (r : ℝ) :
    zeroCoordinates {poleValueIndex d D}
      (Function.update x (poleValueIndex d D) r) =
    zeroCoordinates {poleValueIndex d D} x := by
  funext i
  by_cases hi : i = poleValueIndex d D
  · subst i
    simp
  · simp [zeroCoordinates, Function.updateFinset, hi]


/-- Pointwise domination by the independent tangent small ball and the scalar
pole-value shift integrand. -/
theorem weightedChartPoint_update_le_scalarMajorant
    {d D q : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u : Fin d → ℝ} (hu : euclideanNorm u < 2)
    (x : MonomialIndex (d + 1) D → ℝ) (r eta eps : ℝ) :
    weightedChartPoint q sign eta eps u
        (chartRotatedForm hsign u
          (WithLp.toLp 2 (Function.update x (poleValueIndex d D) r))) ≤
      if euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) < eta then
        ENNReal.ofReal
            ((1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ q) *
          ({t : ℝ | HasSmallStretch
              (chartHessianMatrix sign
                  (chartRotatedForm hsign u
                    (removePoleValue (WithLp.toLp 2 x))) u -
                (((D : ℝ) * chartScale u ^ 2) * t) •
                  (1 : Matrix (Fin d) (Fin d) ℝ))
              (8 * eps)}).indicator
            (fun t ↦ ENNReal.ofReal
              ((1 + |t|) ^ q *
                |(chartHessianMatrix sign
                    (chartRotatedForm hsign u
                      (removePoleValue (WithLp.toLp 2 x))) u -
                  (((D : ℝ) * chartScale u ^ 2) * t) •
                    (1 : Matrix (Fin d) (Fin d) ℝ)).det|)) r
      else 0 := by
  classical
  let z : StandardCoeff (d + 1) D :=
    WithLp.toLp 2 (Function.update x (poleValueIndex d D) r)
  let z0 : StandardCoeff (d + 1) D := removePoleValue (WithLp.toLp 2 x)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    chartHessianMatrix sign (chartRotatedForm hsign u z0) u
  let c : ℝ := (D : ℝ) * chartScale u ^ 2
  have hz0 : removePoleValue z = z0 := by
    dsimp [z, z0]
    rw [removePoleValue_toLp_eq_zeroCoordinates,
      removePoleValue_toLp_eq_zeroCoordinates, zeroValueCoordinates_update]
  have hzvalue : z (poleValueIndex d D) = r := by
    simp [z]
  have hmatrix :
      chartHessianMatrix sign (chartRotatedForm hsign u z) u =
        M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [chartHessianMatrix_chartRotatedForm_decomposition hsign hEven]
    simp only [hz0, hzvalue]
    rfl
  have hjac :
      chartJacobian sign (chartRotatedForm hsign u z) u =
        |(M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ)).det| := by
    unfold chartJacobian
    rw [← chartHessianMatrix_det, hmatrix]
  have hbw :
      (chartRotatedForm hsign u z).bwNorm ^ q ≤
        (1 + ‖z0‖) ^ q * (1 + |r|) ^ q := by
    have hnorm : ‖z‖ ≤ ‖z0‖ + |r| := by
      dsimp [z0]
      simpa [z] using norm_update_value_le (WithLp.toLp 2 x) r
    have hfac : ‖z0‖ + |r| ≤ (1 + ‖z0‖) * (1 + |r|) := by
      nlinarith [norm_nonneg z0, abs_nonneg r]
    rw [bwNorm_chartRotatedForm hsign u]
    calc
      ‖z‖ ^ q ≤ ((1 + ‖z0‖) * (1 + |r|)) ^ q :=
        pow_le_pow_left₀ (norm_nonneg z) (hnorm.trans hfac) q
      _ = (1 + ‖z0‖) ^ q * (1 + |r|) ^ q := mul_pow _ _ _
  unfold weightedChartPoint
  change ENNReal.ofReal ((chartRotatedForm hsign u z).bwNorm ^ q) *
      (if euclideanNorm (chartGradient sign (chartRotatedForm hsign u z) u) < eta ∧
          chartMinStretch sign (chartRotatedForm hsign u z) u < 8 * eps then
        ENNReal.ofReal (chartJacobian sign (chartRotatedForm hsign u z) u)
       else 0) ≤ _
  by_cases hevent :
      euclideanNorm (chartGradient sign (chartRotatedForm hsign u z) u) < eta ∧
        chartMinStretch sign (chartRotatedForm hsign u z) u < 8 * eps
  · have htan := uniform_gradient_scale_lt hD hsign hu z hevent.1
    have htanx :
        euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) < eta := by
      dsimp [z] at htan
      simpa [Function.update,
        (poleValueIndex_ne_poleLinearIndex d D (by omega) _).symm] using htan
    have hsmall :
        HasSmallStretch (M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (8 * eps) := by
      rw [← hmatrix]
      exact chartMinStretch_small_implies_matrix sign hd _ u hevent.2
    simp only [if_pos hevent, if_pos htanx]
    rw [Set.indicator_of_mem (show r ∈
      {t : ℝ | HasSmallStretch
        (chartHessianMatrix sign
            (chartRotatedForm hsign u
              (removePoleValue (WithLp.toLp 2 x))) u -
          (((D : ℝ) * chartScale u ^ 2) * t) •
            (1 : Matrix (Fin d) (Fin d) ℝ)) (8 * eps)} by
        simpa [M, c, z0] using hsmall)]
    rw [hjac]
    rw [← ENNReal.ofReal_mul (pow_nonneg (Form.bwNorm_nonneg _) q)]
    rw [← ENNReal.ofReal_mul
      (pow_nonneg (by positivity : 0 ≤ 1 + ‖z0‖) q)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hbw, abs_nonneg
      ((M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ)).det),
      pow_nonneg (by positivity : 0 ≤ 1 + |r|) q]
  · simp only [if_neg hevent, mul_zero, zero_le]


/-- A fixed coefficient controlling one pole-value fiber after the tangent coordinates
and all remaining coefficients have been frozen. -/
def chartPointFiberCoefficient (d q : ℕ) (K : ℝ) : ℝ :=
  (d : ℝ) * 25 * 5 ^ q * 2 ^ d *
    (1 + (d : ℝ) * K) ^ (q + d) * 64

theorem chartPointFiberCoefficient_pos {d q : ℕ} (hd : 0 < d)
    {K : ℝ} (hK : 0 < K) :
    0 < chartPointFiberCoefficient d q K := by
  unfold chartPointFiberCoefficient
  positivity

/-- The scalar pole-value fiber is quadratically small in eps, with a polynomial
majorant in the complementary Gaussian coordinates. -/
theorem lintegral_weightedChartPoint_update_le
    {d D q : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    {K : ℝ} (hKpos : 0 < K)
    (hK : ∀ (G : Form (d + 1) D) (v : Fin d → ℝ),
      v ∈ innerChartOuterBall d → ‖chartHessian sign G v‖ ≤ K * G.bwNorm)
    {u : Fin d → ℝ} (hu : euclideanNorm u < 2)
    (x : MonomialIndex (d + 1) D → ℝ)
    {eta eps : ℝ} (heps : 0 < eps) (heps_small : eps ≤ 1 / 16) :
    (∫⁻ r, weightedChartPoint q sign eta eps u
        (chartRotatedForm hsign u
          (WithLp.toLp 2 (Function.update x (poleValueIndex d D) r)))
        ∂(ProbabilityTheory.gaussianReal 0 1)) ≤
      if euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) < eta then
        ENNReal.ofReal
          (chartPointFiberCoefficient d q K * eps ^ 2 *
            (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d))
      else 0 := by
  classical
  let z0 : StandardCoeff (d + 1) D := removePoleValue (WithLp.toLp 2 x)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    chartHessianMatrix sign (chartRotatedForm hsign u z0) u
  let c : ℝ := (D : ℝ) * chartScale u ^ 2
  let L : ℝ := (d : ℝ) * K * ‖z0‖
  have hc_lower : 8 / 25 ≤ c := by
    dsimp [c]
    exact chart_scalar_shift_lower hD hu
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hc_lower
  have huouter : u ∈ innerChartOuterBall d := by
    rw [innerChartOuterBall, Metric.mem_closedBall, dist_zero_right]
    rw [Pi.norm_def, ← NNReal.coe_ofNat, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _hi
    change ‖u i‖ ≤ (2 : ℝ)
    simpa [Real.norm_eq_abs] using
      abs_apply_le_of_euclideanNorm_le (le_of_lt hu) i
  have hL0 : 0 ≤ L := by
    dsimp [L]
    positivity
  have hLeigen :
      ∀ j, |(chartHessianMatrix_isHermitian sign
          (chartRotatedForm hsign u z0) u).eigenvalues j| ≤ L := by
    intro j
    dsimp [L, M]
    exact abs_frozen_chartHessianMatrix_eigenvalue_le hd hsign hK u huouter
      (WithLp.toLp 2 x) j
  have heps8 : 0 < 8 * eps := by positivity
  have hepshalf : 8 * eps ≤ 1 / 2 := by linarith
  have hscalar :=
    lintegral_weighted_abs_det_smallStretch_le_coefficient
      (q := q) (chartHessianMatrix_isHermitian sign
        (chartRotatedForm hsign u z0) u)
      hc heps8 hepshalf hL0 hLeigen
  have hbase : 0 ≤ (d : ℝ) * K := mul_nonneg (Nat.cast_nonneg d) hKpos.le
  have hLpoly :
      (1 + L) ^ (q + d) ≤
        (1 + (d : ℝ) * K) ^ (q + d) *
          (1 + ‖z0‖) ^ (q + d) := by
    have hlinear :
        1 + L ≤ (1 + (d : ℝ) * K) * (1 + ‖z0‖) := by
      dsimp [L]
      nlinarith [norm_nonneg z0]
    calc
      (1 + L) ^ (q + d) ≤
          ((1 + (d : ℝ) * K) * (1 + ‖z0‖)) ^ (q + d) :=
        pow_le_pow_left₀ (by positivity) hlinear (q + d)
      _ = (1 + (d : ℝ) * K) ^ (q + d) *
          (1 + ‖z0‖) ^ (q + d) := mul_pow _ _ _
  have hcoef :
      scalarShiftCoefficient d q c L ≤
        (d : ℝ) * 25 * 5 ^ q * 2 ^ d *
          (1 + (d : ℝ) * K) ^ (q + d) *
            (1 + ‖z0‖) ^ (q + d) := by
    calc
      scalarShiftCoefficient d q c L ≤
          (d : ℝ) * 25 * 5 ^ q * 2 ^ d * (1 + L) ^ (q + d) :=
        scalarShiftCoefficient_le_polynomial hc_lower hL0
      _ ≤ (d : ℝ) * 25 * 5 ^ q * 2 ^ d *
          ((1 + (d : ℝ) * K) ^ (q + d) *
            (1 + ‖z0‖) ^ (q + d)) := by gcongr
      _ = (d : ℝ) * 25 * 5 ^ q * 2 ^ d *
          (1 + (d : ℝ) * K) ^ (q + d) *
            (1 + ‖z0‖) ^ (q + d) := by ring
  by_cases htan :
      euclideanNorm
        (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) < eta
  · rw [if_pos htan]
    calc
      (∫⁻ r, weightedChartPoint q sign eta eps u
          (chartRotatedForm hsign u
            (WithLp.toLp 2 (Function.update x (poleValueIndex d D) r)))
          ∂(ProbabilityTheory.gaussianReal 0 1)) ≤
        ∫⁻ r, ENNReal.ofReal ((1 + ‖z0‖) ^ q) *
          ({t : ℝ | HasSmallStretch
              (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (8 * eps)}).indicator
            (fun t ↦ ENNReal.ofReal
              ((1 + |t|) ^ q *
                |(M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)) r
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
        apply lintegral_mono
        intro r
        simpa [z0, M, c, htan] using
          weightedChartPoint_update_le_scalarMajorant (q := q) hd hD hEven hsign hu
            x r eta eps
      _ = ENNReal.ofReal ((1 + ‖z0‖) ^ q) *
          ∫⁻ r,
            ({t : ℝ | HasSmallStretch
                (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (8 * eps)}).indicator
              (fun t ↦ ENNReal.ofReal
                ((1 + |t|) ^ q *
                  |(M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)) r
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
        apply lintegral_const_mul'
        simp
      _ ≤ ENNReal.ofReal ((1 + ‖z0‖) ^ q) *
          ∫⁻ r in {t : ℝ | HasSmallStretch
              (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (8 * eps)},
            ENNReal.ofReal
              ((1 + |r|) ^ q *
                |(M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|)
            ∂(ProbabilityTheory.gaussianReal 0 1) := by
        exact mul_le_mul le_rfl
          (lintegral_indicator_le
            (fun r : ℝ ↦ ENNReal.ofReal
              ((1 + |r|) ^ q *
                |(M - (c * r) • (1 : Matrix (Fin d) (Fin d) ℝ)).det|))
            {t : ℝ | HasSmallStretch
              (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (8 * eps)})
          bot_le bot_le
      _ ≤ ENNReal.ofReal ((1 + ‖z0‖) ^ q) *
          ENNReal.ofReal (scalarShiftCoefficient d q c L * (8 * eps) ^ 2) := by
        exact mul_le_mul le_rfl (by simpa [M, c] using hscalar) bot_le bot_le
      _ ≤ ENNReal.ofReal
          (chartPointFiberCoefficient d q K * eps ^ 2 *
            (1 + ‖z0‖) ^ (2 * q + d)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (by positivity) q)]
        apply ENNReal.ofReal_le_ofReal
        unfold chartPointFiberCoefficient
        calc
          (1 + ‖z0‖) ^ q *
              (scalarShiftCoefficient d q c L * (8 * eps) ^ 2)
              ≤ (1 + ‖z0‖) ^ q *
                (((d : ℝ) * 25 * 5 ^ q * 2 ^ d *
                  (1 + (d : ℝ) * K) ^ (q + d) *
                    (1 + ‖z0‖) ^ (q + d)) * (8 * eps) ^ 2) := by
                gcongr
          _ = ((d : ℝ) * 25 * 5 ^ q * 2 ^ d *
                (1 + (d : ℝ) * K) ^ (q + d) * 64) *
              eps ^ 2 * (1 + ‖z0‖) ^ (2 * q + d) := by
                rw [show 2 * q + d = q + (q + d) by omega, pow_add]
                ring
  · rw [if_neg htan]
    calc
      (∫⁻ r, weightedChartPoint q sign eta eps u
          (chartRotatedForm hsign u
            (WithLp.toLp 2 (Function.update x (poleValueIndex d D) r)))
          ∂(ProbabilityTheory.gaussianReal 0 1)) ≤ ∫⁻ _r : ℝ, 0 ∂(ProbabilityTheory.gaussianReal 0 1) := by
        apply lintegral_mono
        intro r
        have hpoint := weightedChartPoint_update_le_scalarMajorant (q := q)
          hd hD hEven hsign hu x r eta eps
        simpa [htan] using hpoint
      _ = 0 := by simp


/-- At every point of the outer chart ball, the weighted bad-jet integral has the
uniform eta^d eps^2 bound. -/
theorem exists_weightedChartPoint_lintegral_le
    {d D q : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Fin d → ℝ, euclideanNorm u < 2 →
      ∀ eta eps : ℝ, 0 < eta → eta ≤ 1 → 0 < eps → eps ≤ 1 / 16 →
        (∫⁻ G, weightedChartPoint q sign eta eps u G ∂(law (d + 1) D)) ≤
          ENNReal.ofReal (C * eta ^ d * eps ^ 2) := by
  classical
  obtain ⟨K, hKpos, hK⟩ :=
    exists_uniform_chartHessian_norm_le_bwNorm sign d D
  obtain ⟨B, hBpos, hB⟩ :=
    exists_gaussianProduct_weighted_block_smallBall
      (poleLinearIndex d D (by omega))
      (poleLinearIndex_injective d D (by omega))
      (2 * q + d) (by norm_num : (0 : ℝ) < 2 / 5)
  let A : ℝ := chartPointFiberCoefficient d q K
  let C : ℝ := A * 2 ^ (2 * q + d) * B
  have hApos : 0 < A := chartPointFiberCoefficient_pos hd hKpos
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro u hu eta eps heta heta_one heps heps_small
  let ι := MonomialIndex (d + 1) D
  let μ : ι → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  let f : (ι → ℝ) → ENNReal := fun x ↦
    weightedChartPoint q sign eta eps u
      (chartRotatedForm hsign u (WithLp.toLp 2 x))
  let g : (ι → ℝ) → ENNReal := fun x ↦
    if euclideanNorm
        (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) < eta then
      ENNReal.ofReal
        (A * eps ^ 2 *
          (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d))
    else 0
  have hf : Measurable f := by
    unfold f
    exact (measurable_weightedChartPoint sign eta eps u).comp
      ((continuous_standardToForm.comp
        ((coefficientRotation (D := D)
          (stereographicRotation hsign u)).continuous)).measurable.comp
            (WithLp.measurable_toLp 2 _))
  have hg : Measurable g := by
    unfold g
    apply Measurable.ite
    · have htangent : Measurable (fun x : ι → ℝ ↦
          euclideanNorm
            (fun a ↦ (2 / 5 : ℝ) *
              x (poleLinearIndex d D (by omega) a))) := by
        unfold euclideanNorm
        fun_prop
      exact measurableSet_lt htangent measurable_const
    · apply ENNReal.measurable_ofReal.comp
      have hremove : Measurable (fun x : ι → ℝ ↦
          ‖removePoleValue (WithLp.toLp 2 x)‖) := by
        unfold removePoleValue
        fun_prop
      fun_prop
    · exact measurable_const
  have hfg :
      ∫⋯∫⁻_{poleValueIndex d D}, f ∂μ ≤
        ∫⋯∫⁻_{poleValueIndex d D}, g ∂μ := by
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    calc
      (∫⁻ r, f (Function.update x (poleValueIndex d D) r)
          ∂ProbabilityTheory.gaussianReal 0 1) ≤
        if euclideanNorm
            (fun a ↦ (2 / 5 : ℝ) *
              x (poleLinearIndex d D (by omega) a)) < eta then
          ENNReal.ofReal
            (A * eps ^ 2 *
              (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d))
        else 0 := by
          simpa [f, A] using
            lintegral_weightedChartPoint_update_le hd hD hEven hsign
              hKpos hK hu x heps heps_small
      _ = ∫⁻ r, g (Function.update x (poleValueIndex d D) r)
          ∂ProbabilityTheory.gaussianReal 0 1 := by
        symm
        have hremove (r : ℝ) :
            removePoleValue
                (WithLp.toLp 2 (Function.update x (poleValueIndex d D) r)) =
              removePoleValue (WithLp.toLp 2 x) := by
          rw [removePoleValue_toLp_eq_zeroCoordinates,
            removePoleValue_toLp_eq_zeroCoordinates, zeroValueCoordinates_update]
        have hgupdate (r : ℝ) :
            g (Function.update x (poleValueIndex d D) r) = g x := by
          unfold g
          rw [hremove r]
          have htangent :
              (fun a ↦ (2 / 5 : ℝ) *
                (Function.update x (poleValueIndex d D) r)
                  (poleLinearIndex d D (by omega) a)) =
                fun a ↦ (2 / 5 : ℝ) *
                  x (poleLinearIndex d D (by omega) a) := by
            funext a
            simp [Function.update,
              (poleValueIndex_ne_poleLinearIndex d D (by omega) a).symm]
          rw [htangent]
        calc
          (∫⁻ r, g (Function.update x (poleValueIndex d D) r)
              ∂ProbabilityTheory.gaussianReal 0 1) =
              ∫⁻ _r : ℝ, g x ∂ProbabilityTheory.gaussianReal 0 1 := by
                apply lintegral_congr
                intro r
                exact hgupdate r
          _ = g x := by simp
          _ = if euclideanNorm
                (fun a ↦ (2 / 5 : ℝ) *
                  x (poleLinearIndex d D (by omega) a)) < eta then
                ENNReal.ofReal
                  (A * eps ^ 2 *
                    (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d))
              else 0 := by rfl
  have hmain :
      (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x, g x ∂Measure.pi μ :=
    lintegral_le_of_lmarginal_le (μ := μ) {poleValueIndex d D} hf hg hfg
  have hremove_norm (x : ι → ℝ) :
      ‖removePoleValue (WithLp.toLp 2 x)‖ ≤
        2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ :=
    norm_removePoleValue_le_two_mul (WithLp.toLp 2 x)
  have hweight (x : ι → ℝ) :
      (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d) ≤
        2 ^ (2 * q + d) *
          (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ (2 * q + d) := by
    have hn := hremove_norm x
    have hlinear :
        1 + ‖removePoleValue (WithLp.toLp 2 x)‖ ≤
          2 * (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) := by
      linarith [norm_nonneg
        (WithLp.toLp 2 x : EuclideanSpace ℝ ι)]
    calc
      (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d) ≤
          (2 * (1 + ‖(WithLp.toLp 2 x :
            EuclideanSpace ℝ ι)‖)) ^ (2 * q + d) :=
        pow_le_pow_left₀ (by positivity) hlinear (2 * q + d)
      _ = 2 ^ (2 * q + d) *
          (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^ (2 * q + d) :=
        mul_pow _ _ _
  have hg_bound :
      (∫⁻ x, g x ∂Measure.pi μ) ≤
        ENNReal.ofReal (A * eps ^ 2 * 2 ^ (2 * q + d)) *
          ENNReal.ofReal (B * eta ^ d) := by
    calc
      (∫⁻ x, g x ∂Measure.pi μ) ≤
          ∫⁻ x, ENNReal.ofReal (A * eps ^ 2 * 2 ^ (2 * q + d)) *
            (if euclideanNorm
                (fun a ↦ (2 / 5 : ℝ) *
                  x (poleLinearIndex d D (by omega) a)) < eta then
              ENNReal.ofReal
                ((1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^
                  (2 * q + d))
             else 0) ∂Measure.pi μ := by
        apply lintegral_mono
        intro x
        by_cases hx : euclideanNorm
            (fun a ↦ (2 / 5 : ℝ) *
              x (poleLinearIndex d D (by omega) a)) < eta
        · simp only [g, hx, if_true]
          rw [← ENNReal.ofReal_mul
            (mul_nonneg (mul_nonneg hApos.le (sq_nonneg eps))
              (pow_nonneg (by norm_num) (2 * q + d)))]
          apply ENNReal.ofReal_le_ofReal
          have hconst : 0 ≤ A * eps ^ 2 := mul_nonneg hApos.le (sq_nonneg eps)
          calc
            A * eps ^ 2 *
                (1 + ‖removePoleValue (WithLp.toLp 2 x)‖) ^ (2 * q + d) ≤
              A * eps ^ 2 *
                (2 ^ (2 * q + d) *
                  (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^
                    (2 * q + d)) :=
              mul_le_mul_of_nonneg_left (hweight x) hconst
            _ = (A * eps ^ 2 * 2 ^ (2 * q + d)) *
                (1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^
                  (2 * q + d) := by ring
        · simp [g, hx]
      _ = ENNReal.ofReal (A * eps ^ 2 * 2 ^ (2 * q + d)) *
          ∫⁻ x,
            (if euclideanNorm
                (fun a ↦ (2 / 5 : ℝ) *
                  x (poleLinearIndex d D (by omega) a)) < eta then
              ENNReal.ofReal
                ((1 + ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖) ^
                  (2 * q + d))
             else 0) ∂Measure.pi μ := by
        apply lintegral_const_mul
        apply Measurable.ite
        · have htangent : Measurable (fun x : ι → ℝ ↦
              euclideanNorm
                (fun a ↦ (2 / 5 : ℝ) *
                  x (poleLinearIndex d D (by omega) a))) := by
            unfold euclideanNorm
            fun_prop
          exact measurableSet_lt htangent measurable_const
        · fun_prop
        · exact measurable_const
      _ ≤ ENNReal.ofReal (A * eps ^ 2 * 2 ^ (2 * q + d)) *
          ENNReal.ofReal (B * eta ^ d) := by
        exact mul_le_mul le_rfl
          (by simpa [μ, ι] using hB eta heta heta_one) bot_le bot_le
  rw [lintegral_law_eq_chartRotatedForm_pi hsign u
    (measurable_weightedChartPoint sign eta eps u)]
  change (∫⁻ x, f x ∂Measure.pi μ) ≤ _
  calc
    (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x, g x ∂Measure.pi μ := hmain
    _ ≤ ENNReal.ofReal (A * eps ^ 2 * 2 ^ (2 * q + d)) *
        ENNReal.ofReal (B * eta ^ d) := hg_bound
    _ = ENNReal.ofReal (C * eta ^ d * eps ^ 2) := by
      rw [← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hApos.le (sq_nonneg eps))
          (pow_nonneg (by norm_num) (2 * q + d)))]
      congr 1
      dsimp [C]
      ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
