import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanChartDetectorEstimate

/-!
# Almost-sure regularity of Kostlan chart critical points

A finite grid covers every degenerate critical point.  At a fixed grid point the independent
tangent-gradient block contributes d small coordinates and the pole-value scalar shift
contributes one more, so the grid union has vanishing probability.
-/

open Finset Function Matrix MeasureTheory Set Filter
open scoped BigOperators ENNReal

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

theorem uniform_gradient_scale_le
    {d D : ℕ} (hD : 2 ≤ D) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u : Fin d → ℝ} (hu : euclideanNorm u < 2)
    (z : StandardCoeff (d + 1) D) {r : ℝ}
    (hgrad : euclideanNorm
      (chartGradient sign (chartRotatedForm hsign u z) u) ≤ r) :
    euclideanNorm
        (fun a ↦ (2 / 5 : ℝ) * z (poleLinearIndex d D (by omega) a)) ≤ r := by
  rw [chartGradient_norm_chartRotatedForm (by omega) hsign] at hgrad
  rw [euclideanNorm_const_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
  have hsqrt : 1 ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ D by omega))
  have hscale := two_fifths_lt_chartScale_of_euclideanNorm_lt_two hu
  have hnorm : 0 ≤ euclideanNorm
      (fun a ↦ z (poleLinearIndex d D (by omega) a)) := by
    unfold euclideanNorm
    positivity
  have hcoeff : (2 / 5 : ℝ) ≤ chartScale u * Real.sqrt D := by
    calc
      (2 / 5 : ℝ) ≤ chartScale u := le_of_lt hscale
      _ = chartScale u * 1 := by ring
      _ ≤ chartScale u * Real.sqrt D :=
        mul_le_mul_of_nonneg_left hsqrt (le_of_lt (chartScale_pos u))
  exact (mul_le_mul_of_nonneg_right hcoeff hnorm).trans hgrad

def chartApproxIndicator {d D : ℕ} (sign r : ℝ)
    (u : Fin d → ℝ) (G : Form (d + 1) D) : ENNReal :=
  if euclideanNorm (chartGradient sign G u) ≤ r ∧
      chartMinStretch sign G u ≤ r then 1 else 0

theorem measurable_chartApproxIndicator {d D : ℕ} (sign r : ℝ)
    (u : Fin d → ℝ) :
    Measurable (chartApproxIndicator (D := D) sign r u) := by
  unfold chartApproxIndicator
  apply Measurable.ite
  · exact (measurableSet_le
      ((continuous_euclideanNorm.comp
        ((continuous_chartGradient sign).comp
          (continuous_id.prodMk continuous_const))).measurable)
      measurable_const).inter
      (measurableSet_le
        ((continuous_chartMinStretch sign).comp
          (continuous_id.prodMk continuous_const) |>.measurable)
        measurable_const)
  · exact measurable_const
  · exact measurable_const

theorem chartApproxIndicator_update_le_scalar
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u : Fin d → ℝ} (hu : euclideanNorm u < 2)
    (x : MonomialIndex (d + 1) D → ℝ) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    chartApproxIndicator sign r u
        (chartRotatedForm hsign u
          (WithLp.toLp 2 (Function.update x (poleValueIndex d D) t))) ≤
      if euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) ≤ r then
        ({s : ℝ | HasSmallStretch
            (chartHessianMatrix sign
                (chartRotatedForm hsign u
                  (removePoleValue (WithLp.toLp 2 x))) u -
              (((D : ℝ) * chartScale u ^ 2) * s) •
                (1 : Matrix (Fin d) (Fin d) ℝ))
            (2 * r)}).indicator (fun _ ↦ (1 : ENNReal)) t
      else 0 := by
  classical
  let z : StandardCoeff (d + 1) D :=
    WithLp.toLp 2 (Function.update x (poleValueIndex d D) t)
  let z0 : StandardCoeff (d + 1) D := removePoleValue (WithLp.toLp 2 x)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    chartHessianMatrix sign (chartRotatedForm hsign u z0) u
  let c : ℝ := (D : ℝ) * chartScale u ^ 2
  have hz0 : removePoleValue z = z0 := by
    dsimp [z, z0]
    rw [removePoleValue_toLp_eq_zeroCoordinates,
      removePoleValue_toLp_eq_zeroCoordinates, zeroValueCoordinates_update]
  have hzvalue : z (poleValueIndex d D) = t := by simp [z]
  have hmatrix :
      chartHessianMatrix sign (chartRotatedForm hsign u z) u =
        M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [chartHessianMatrix_chartRotatedForm_decomposition hsign hEven]
    simp only [hz0, hzvalue]
    rfl
  unfold chartApproxIndicator
  change (if euclideanNorm (chartGradient sign (chartRotatedForm hsign u z) u) ≤ r ∧
      chartMinStretch sign (chartRotatedForm hsign u z) u ≤ r then 1 else 0) ≤ _
  by_cases hevent :
      euclideanNorm (chartGradient sign (chartRotatedForm hsign u z) u) ≤ r ∧
        chartMinStretch sign (chartRotatedForm hsign u z) u ≤ r
  · have htan := uniform_gradient_scale_le hD hsign hu z hevent.1
    have htanx :
        euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) ≤ r := by
      dsimp [z] at htan
      simpa [Function.update,
        (poleValueIndex_ne_poleLinearIndex d D (by omega) _).symm] using htan
    have hsmall :
        HasSmallStretch (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (2 * r) := by
      rw [← hmatrix]
      exact chartMinStretch_small_implies_matrix sign hd _ u
        (lt_of_le_of_lt hevent.2 (by linarith))
    simp only [if_pos hevent, if_pos htanx]
    rw [Set.indicator_of_mem (show t ∈
      {s : ℝ | HasSmallStretch
        (chartHessianMatrix sign
            (chartRotatedForm hsign u
              (removePoleValue (WithLp.toLp 2 x))) u -
          (((D : ℝ) * chartScale u ^ 2) * s) •
            (1 : Matrix (Fin d) (Fin d) ℝ))
        (2 * r)} by
      simpa [M, c, z0] using hsmall)]
  · simp [hevent]

/-- A fixed chart point has an unweighted bad-jet probability of order r^(d+1). -/
theorem chartApproxEvent_measure_le
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    {u : Fin d → ℝ} (hu : euclideanNorm u < 2)
    {r : ℝ} (hr : 0 < r) :
    law (d + 1) D
      {G | euclideanNorm (chartGradient sign G u) ≤ r ∧
        chartMinStretch sign G u ≤ r} ≤
      ENNReal.ofReal
        ((25 : ℝ) * d * 5 ^ d * r ^ (d + 1)) := by
  classical
  let ι := MonomialIndex (d + 1) D
  let μ : ι → Measure ℝ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  let f : (ι → ℝ) → ENNReal := fun x ↦
    chartApproxIndicator sign r u
      (chartRotatedForm hsign u (WithLp.toLp 2 x))
  let g : (ι → ℝ) → ENNReal := fun x ↦
    if euclideanNorm
        (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) ≤ r then
      ENNReal.ofReal ((25 : ℝ) * d * r)
    else 0
  have hf : Measurable f := by
    unfold f
    exact (measurable_chartApproxIndicator sign r u).comp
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
      exact measurableSet_le htangent measurable_const
    · exact measurable_const
    · exact measurable_const
  have hfg :
      ∫⋯∫⁻_{poleValueIndex d D}, f ∂μ ≤
        ∫⋯∫⁻_{poleValueIndex d D}, g ∂μ := by
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    change (∫⁻ t, f (Function.update x (poleValueIndex d D) t)
        ∂ProbabilityTheory.gaussianReal 0 1) ≤
      ∫⁻ t, g (Function.update x (poleValueIndex d D) t)
        ∂ProbabilityTheory.gaussianReal 0 1
    have hc_lower : 8 / 25 ≤ (D : ℝ) * chartScale u ^ 2 :=
      chart_scalar_shift_lower hD hu
    have hc : 0 < (D : ℝ) * chartScale u ^ 2 :=
      lt_of_lt_of_le (by norm_num) hc_lower
    let z0 : StandardCoeff (d + 1) D := removePoleValue (WithLp.toLp 2 x)
    let M : Matrix (Fin d) (Fin d) ℝ :=
      chartHessianMatrix sign (chartRotatedForm hsign u z0) u
    let c : ℝ := (D : ℝ) * chartScale u ^ 2
    let T : Set ℝ :=
      {t | HasSmallStretch
        (M - (c * t) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * r)}
    have hreal : (ProbabilityTheory.gaussianReal 0 1).real T ≤
        (25 : ℝ) * d * r := by
      calc
        (ProbabilityTheory.gaussianReal 0 1).real T ≤
            (ProbabilityTheory.gaussianReal 0 1).real
              {t | HasSmallShiftedEigenvalue
                (chartHessianMatrix_isHermitian sign
                  (chartRotatedForm hsign u z0) u) c t (4 * r)} := by
              apply measureReal_mono
              · intro t ht
                change HasSmallShiftedEigenvalue
                  (chartHessianMatrix_isHermitian sign
                    (chartRotatedForm hsign u z0) u) c t (4 * r)
                simpa only [show 2 * (2 * r) = 4 * r by ring] using
                  hasSmallShiftedEigenvalue_two_mul_of_smallStretch
                    (chartHessianMatrix_isHermitian sign
                      (chartRotatedForm hsign u z0) u)
                    c t (2 * r) (by positivity) ht
              · exact measure_ne_top _ _
        _ ≤ d * (2 * (4 * r) / c) :=
          smallShiftedEigenvalue_probability_le
            (chartHessianMatrix_isHermitian sign
              (chartRotatedForm hsign u z0) u) hc (by positivity)
        _ ≤ (25 : ℝ) * d * r := by
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have hfrac : 2 * (4 * r) / c ≤ 25 * r := by
            rw [div_le_iff₀ hc]
            have hgap : 0 ≤ (D : ℝ) * chartScale u ^ 2 - 8 / 25 :=
              sub_nonneg.mpr hc_lower
            nlinarith [mul_nonneg hr.le hgap]
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left hfrac hd0
    have hmeasure : ProbabilityTheory.gaussianReal 0 1 T ≤
        ENNReal.ofReal ((25 : ℝ) * d * r) := by
      rw [show ProbabilityTheory.gaussianReal 0 1 T =
          ENNReal.ofReal ((ProbabilityTheory.gaussianReal 0 1).real T) by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
      exact ENNReal.ofReal_le_ofReal hreal
    by_cases htan :
        euclideanNorm
          (fun a ↦ (2 / 5 : ℝ) * x (poleLinearIndex d D (by omega) a)) ≤ r
    · rw [show (∫⁻ t, g (Function.update x (poleValueIndex d D) t)
          ∂ProbabilityTheory.gaussianReal 0 1) =
          ENNReal.ofReal ((25 : ℝ) * d * r) by
        have hgupdate (t : ℝ) :
            g (Function.update x (poleValueIndex d D) t) =
              ENNReal.ofReal ((25 : ℝ) * d * r) := by
          unfold g
          rw [if_pos]
          simpa [Function.update,
            (poleValueIndex_ne_poleLinearIndex d D (by omega) _).symm] using htan
        simp_rw [hgupdate]
        simp]
      calc
        (∫⁻ t, f (Function.update x (poleValueIndex d D) t)
            ∂ProbabilityTheory.gaussianReal 0 1) ≤
          ∫⁻ t, T.indicator (fun _ ↦ (1 : ENNReal)) t
            ∂ProbabilityTheory.gaussianReal 0 1 := by
              apply lintegral_mono
              intro t
              simpa [f, z0, M, c, htan, T] using
                chartApproxIndicator_update_le_scalar hd hD hEven hsign hu x t hr
        _ ≤ ProbabilityTheory.gaussianReal 0 1 T :=
          lintegral_indicator_one_le T
        _ ≤ ENNReal.ofReal ((25 : ℝ) * d * r) := hmeasure
    · have hzero :
          (∫⁻ t, f (Function.update x (poleValueIndex d D) t)
              ∂ProbabilityTheory.gaussianReal 0 1) = 0 := by
        apply le_antisymm
        · calc
            (∫⁻ t, f (Function.update x (poleValueIndex d D) t)
                ∂ProbabilityTheory.gaussianReal 0 1) ≤ ∫⁻ _t : ℝ, 0
                ∂ProbabilityTheory.gaussianReal 0 1 := by
                  apply lintegral_mono
                  intro t
                  have hp := chartApproxIndicator_update_le_scalar
                    hd hD hEven hsign hu x t hr
                  simpa [f, htan] using hp
            _ = 0 := by simp
        · exact bot_le
      rw [hzero]
      exact bot_le
  have hmain :
      (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x, g x ∂Measure.pi μ :=
    lintegral_le_of_lmarginal_le (μ := μ) {poleValueIndex d D} hf hg hfg
  let s : Finset ι := Finset.univ.image (poleLinearIndex d D (by omega))
  have hsigma : (0 : ℝ) < 2 / 5 := by norm_num
  have hradius : 0 ≤ r / (2 / 5 : ℝ) := div_nonneg hr.le hsigma.le
  have hgbox :
      (∫⁻ x, g x ∂Measure.pi μ) ≤
        ENNReal.ofReal ((2 * (r / (2 / 5 : ℝ))) ^ s.card) *
          ENNReal.ofReal ((25 : ℝ) * d * r) := by
    have hboxraw := gaussianProduct_lintegral_le_coordinateBox s hradius hg
      (measurable_const : Measurable
        (fun _ : ι → ℝ ↦ ENNReal.ofReal ((25 : ℝ) * d * r))) (by
        intro x
        by_cases hx :
            euclideanNorm
              (fun a ↦ (2 / 5 : ℝ) *
                x (poleLinearIndex d D (by omega) a)) ≤ r
        · have hbox : x ∈ coordinateBoxOn s (r / (2 / 5 : ℝ)) := by
            intro i
            rcases Finset.mem_image.mp i.property with ⟨a, _ha, hai⟩
            change |x (i : ι)| ≤ r / (2 / 5 : ℝ)
            rw [← hai]
            have hcoord := abs_apply_le_of_euclideanNorm_le hx a
            rw [abs_mul, abs_of_pos hsigma] at hcoord
            exact (le_div_iff₀ hsigma).2 (by simpa [mul_comm] using hcoord)
          rw [Set.indicator_of_mem hbox]
          simp [g, hx]
        · simp [g, hx])
    simpa [μ] using hboxraw
  have hcard : s.card = d := by
    unfold s
    rw [Finset.card_image_of_injective Finset.univ
      (poleLinearIndex_injective d D (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have hraw :
      (∫⁻ x, f x ∂Measure.pi μ) ≤
        ENNReal.ofReal ((25 : ℝ) * d * 5 ^ d * r ^ (d + 1)) := by
    calc
      (∫⁻ x, f x ∂Measure.pi μ) ≤ ∫⁻ x, g x ∂Measure.pi μ := hmain
      _ ≤ ENNReal.ofReal ((2 * (r / (2 / 5 : ℝ))) ^ s.card) *
          ENNReal.ofReal ((25 : ℝ) * d * r) := hgbox
      _ = ENNReal.ofReal ((25 : ℝ) * d * 5 ^ d * r ^ (d + 1)) := by
        rw [hcard]
        have hbase : 2 * (r / (2 / 5 : ℝ)) = 5 * r := by
          field_simp
        rw [hbase, ← ENNReal.ofReal_mul
          (pow_nonneg (mul_nonneg (by norm_num) hr.le) d)]
        congr 1
        rw [pow_succ]
        ring
  have hset : MeasurableSet
      {G : Form (d + 1) D |
        euclideanNorm (chartGradient sign G u) ≤ r ∧
          chartMinStretch sign G u ≤ r} := by
    exact (isClosed_le
      (continuous_euclideanNorm.comp
        ((continuous_chartGradient sign).comp
          (continuous_id.prodMk continuous_const)))
      continuous_const).inter
      (isClosed_le
        ((continuous_chartMinStretch sign).comp
          (continuous_id.prodMk continuous_const))
        continuous_const) |>.measurableSet
  have hindicator (G : Form (d + 1) D) :
      {H : Form (d + 1) D |
        euclideanNorm (chartGradient sign H u) ≤ r ∧
          chartMinStretch sign H u ≤ r}.indicator
            (1 : Form (d + 1) D → ENNReal) G =
        chartApproxIndicator sign r u G := by
    by_cases h :
        euclideanNorm (chartGradient sign G u) ≤ r ∧
          chartMinStretch sign G u ≤ r
    · simp [chartApproxIndicator, h]
    · simp [chartApproxIndicator, h]
  rw [← lintegral_indicator_one hset]
  simp_rw [hindicator]
  rw [lintegral_law_eq_chartRotatedForm_pi hsign u
    (measurable_chartApproxIndicator sign r u)]
  exact hraw


/-- The grid union restricted to points where the uniform radius-two chart estimate applies. -/
def boundedDegenerateInnerChartRelevantGridEvent (sign : ℝ) (d D : ℕ)
    (M L : ℝ) (m : ℕ) : Set (Form (d + 1) D) :=
  {G | G.bwNorm ≤ M} ∩
    ⋃ k : innerChartGridIndex d m,
      if euclideanNorm (innerChartGridPoint m k) < 2 then
        chartGridApproxEventAt sign d D m k
          ((d : ℝ) * L * (m : ℝ)⁻¹)
      else ∅

/-- For meshes finer than the dimension, the grid witness selected near a point of the
Euclidean unit ball lies in the radius-two subfamily. -/
theorem exists_uniform_boundedDegenerateInnerChartEvent_relevant_grid_cover
    {d D : ℕ} (hd : 0 < d) (sign M : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, d < m →
      boundedDegenerateInnerChartEvent sign d D M ⊆
        boundedDegenerateInnerChartRelevantGridEvent sign d D M L m := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_chartJet_lipschitz sign d D M
  refine ⟨L, hL, ?_⟩
  intro m hdm G hG
  have hm : 0 < m := lt_trans hd hdm
  obtain ⟨⟨u, hu, hroot, hdet⟩, hM⟩ := hG
  obtain ⟨k, hnear⟩ := exists_innerChartGridPoint_norm_sub_le hm u hu
  let v := innerChartGridPoint m k
  have huouter : u ∈ innerChartOuterBall d :=
    innerChartBall_subset_outerBall d hu
  have hvouter : v ∈ innerChartOuterBall d :=
    innerChartGridPoint_mem_outerBall_of_near hm u hu k hnear
  have hjet := hLip G hM u huouter v hvouter
  have hdist : ‖v - u‖ ≤ (m : ℝ)⁻¹ := by
    rw [norm_sub_rev]
    exact hnear
  have hvEuclidean : euclideanNorm v < 2 := by
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have hdmreal : (d : ℝ) < m := by exact_mod_cast hdm
    have hratio : (d : ℝ) * (m : ℝ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv]
      exact (div_lt_one hmreal).2 hdmreal
    calc
      euclideanNorm v =
          euclideanNorm ((v - u) + u) := by
            congr 1
            exact (sub_add_cancel v u).symm
      _ ≤ euclideanNorm (v - u) + euclideanNorm u :=
        euclideanNorm_add_le _ _
      _ ≤ (d : ℝ) * ‖v - u‖ + 1 :=
        add_le_add (euclideanNorm_le_card_mul_norm hd _) hu
      _ ≤ (d : ℝ) * (m : ℝ)⁻¹ + 1 := by
        gcongr
      _ < 2 := by linarith
  have hgradPi : ‖chartGradient sign G v‖ ≤ L * (m : ℝ)⁻¹ := by
    calc
      ‖chartGradient sign G v‖ =
          ‖chartGradient sign G v - chartGradient sign G u‖ := by
        rw [hroot, sub_zero]
      _ ≤ L * ‖v - u‖ := hjet.1
      _ ≤ L * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hdist hL.le
  have hgradient :
      euclideanNorm (chartGradient sign G v) ≤
        (d : ℝ) * L * (m : ℝ)⁻¹ := by
    calc
      euclideanNorm (chartGradient sign G v)
          ≤ (d : ℝ) * ‖chartGradient sign G v‖ :=
        euclideanNorm_le_card_mul_norm hd _
      _ ≤ (d : ℝ) * (L * (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hgradPi (Nat.cast_nonneg d)
      _ = (d : ℝ) * L * (m : ℝ)⁻¹ := by ring
  have hstretch :
      chartMinStretch sign G v ≤ (d : ℝ) * L * (m : ℝ)⁻¹ := by
    calc
      chartMinStretch sign G v
          ≤ (d : ℝ) *
              ‖chartHessian sign G v - chartHessian sign G u‖ :=
        chartMinStretch_le_card_mul_norm_sub_of_det_eq_zero
          hd sign G u v hdet
      _ ≤ (d : ℝ) * (L * ‖v - u‖) :=
        mul_le_mul_of_nonneg_left hjet.2 (Nat.cast_nonneg d)
      _ ≤ (d : ℝ) * (L * (m : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdist hL.le)
          (Nat.cast_nonneg d)
      _ = (d : ℝ) * L * (m : ℝ)⁻¹ := by ring
  refine ⟨hM, Set.mem_iUnion.2 ⟨k, ?_⟩⟩
  rw [if_pos hvEuclidean]
  exact ⟨hgradient, hstretch⟩

/-- The relevant finite grid union inherits the fixed-point r^(d+1) estimate. -/
theorem boundedDegenerateInnerChartRelevantGridEvent_measure_le
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (M L : ℝ) (hL : 0 < L) {m : ℕ} (hm : 0 < m) :
    law (d + 1) D
        (boundedDegenerateInnerChartRelevantGridEvent sign d D M L m) ≤
      (Fintype.card (innerChartGridIndex d m) : ENNReal) *
        ENNReal.ofReal
          ((25 : ℝ) * d * 5 ^ d *
            ((d : ℝ) * L * (m : ℝ)⁻¹) ^ (d + 1)) := by
  let B : ENNReal :=
    ENNReal.ofReal
      ((25 : ℝ) * d * 5 ^ d *
        ((d : ℝ) * L * (m : ℝ)⁻¹) ^ (d + 1))
  have hr : 0 < (d : ℝ) * L * (m : ℝ)⁻¹ := by
    have hdreal : (0 : ℝ) < d := by exact_mod_cast hd
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hpoint (k : innerChartGridIndex d m) :
      law (d + 1) D
        (if euclideanNorm (innerChartGridPoint m k) < 2 then
          chartGridApproxEventAt sign d D m k
            ((d : ℝ) * L * (m : ℝ)⁻¹)
        else ∅) ≤ B := by
    by_cases hk : euclideanNorm (innerChartGridPoint m k) < 2
    · rw [if_pos hk]
      exact chartApproxEvent_measure_le hd hD hEven hsign hk hr
    · rw [if_neg hk]
      simp
  calc
    law (d + 1) D
        (boundedDegenerateInnerChartRelevantGridEvent sign d D M L m)
        ≤ law (d + 1) D
          (⋃ k : innerChartGridIndex d m,
            if euclideanNorm (innerChartGridPoint m k) < 2 then
              chartGridApproxEventAt sign d D m k
                ((d : ℝ) * L * (m : ℝ)⁻¹)
            else ∅) := measure_mono inter_subset_right
    _ ≤ tsum fun k : innerChartGridIndex d m ↦
          law (d + 1) D
            (if euclideanNorm (innerChartGridPoint m k) < 2 then
              chartGridApproxEventAt sign d D m k
                ((d : ℝ) * L * (m : ℝ)⁻¹)
            else ∅) := measure_iUnion_le _
    _ ≤ tsum fun _k : innerChartGridIndex d m ↦ B :=
      ENNReal.tsum_le_tsum hpoint
    _ = (Fintype.card (innerChartGridIndex d m) : ENNReal) * B := by
      simp
    _ = _ := rfl


/-- Polynomial grid growth cancels all but one inverse mesh factor. -/
theorem relevant_grid_real_bound
    (d k m : ℕ) (hd : 0 < d) (hm : 0 < m) (hkm : k + 1 ≤ m)
    {L : ℝ} (hL : 0 < L) :
    (((2 * m + 1 : ℕ) : ℝ) ^ d) *
        ((25 : ℝ) * d * 5 ^ d *
          ((d : ℝ) * L * (m : ℝ)⁻¹) ^ (d + 1)) ≤
      ((25 : ℝ) * d * 5 ^ d * 3 ^ d *
        ((d : ℝ) * L) ^ (d + 1)) * ((k : ℝ) + 1)⁻¹ := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  have hkmreal : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have hinv : (m : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
    inv_anti₀ hkpos hkmreal
  have hbase : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
    norm_num
    nlinarith
  have hpow : (((2 * m + 1 : ℕ) : ℝ) ^ d) ≤
      (3 * (m : ℝ)) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  calc
    (((2 * m + 1 : ℕ) : ℝ) ^ d) *
          ((25 : ℝ) * d * 5 ^ d *
            ((d : ℝ) * L * (m : ℝ)⁻¹) ^ (d + 1))
        ≤ (3 * (m : ℝ)) ^ d *
          ((25 : ℝ) * d * 5 ^ d *
            ((d : ℝ) * L * (m : ℝ)⁻¹) ^ (d + 1)) := by
          gcongr
    _ = ((25 : ℝ) * d * 5 ^ d * 3 ^ d *
          ((d : ℝ) * L) ^ (d + 1)) * (m : ℝ)⁻¹ := by
          simp only [mul_pow, pow_succ]
          rw [inv_pow]
          field_simp
    _ ≤ ((25 : ℝ) * d * 5 ^ d * 3 ^ d *
          ((d : ℝ) * L) ^ (d + 1)) * ((k : ℝ) + 1)⁻¹ := by
          gcongr

/-- At mesh d+k+1, the bounded degeneracy event has an explicit O(1/(k+1)) bound. -/
theorem boundedDegenerateInnerChartEvent_measure_le_inverse
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (M L : ℝ) (hL : 0 < L) (k : ℕ) :
    law (d + 1) D
        (boundedDegenerateInnerChartRelevantGridEvent sign d D M L
          (d + k + 1)) ≤
      ENNReal.ofReal
        (((25 : ℝ) * d * 5 ^ d * 3 ^ d *
          ((d : ℝ) * L) ^ (d + 1)) * ((k : ℝ) + 1)⁻¹) := by
  have hm : 0 < d + k + 1 := by omega
  have hgrid :=
    boundedDegenerateInnerChartRelevantGridEvent_measure_le
      hd hD hEven hsign M L hL hm
  rw [card_innerChartGridIndex] at hgrid
  calc
    law (d + 1) D
        (boundedDegenerateInnerChartRelevantGridEvent sign d D M L
          (d + k + 1))
        ≤ (((2 * (d + k + 1) + 1) ^ d : ℕ) : ENNReal) *
          ENNReal.ofReal
            ((25 : ℝ) * d * 5 ^ d *
              ((d : ℝ) * L * ((d + k + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1)) :=
      hgrid
    _ = ENNReal.ofReal
        (((((2 * (d + k + 1) + 1) ^ d : ℕ) : ℝ)) *
          ((25 : ℝ) * d * 5 ^ d *
            ((d : ℝ) * L * ((d + k + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1))) := by
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal
        (((25 : ℝ) * d * 5 ^ d * 3 ^ d *
          ((d : ℝ) * L) ^ (d + 1)) * ((k : ℝ) + 1)⁻¹) :=
      ENNReal.ofReal_le_ofReal (by
        simpa only [Nat.cast_pow] using
          relevant_grid_real_bound d k (d + k + 1) hd hm (by omega) hL)


/-- Kostlan forms almost surely have no degenerate critical point in either fixed chart. -/
theorem measure_degenerateInnerChartEvent_eq_zero
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D)
    {sign : ℝ} (hsign : sign ^ 2 = 1) :
    law (d + 1) D (degenerateInnerChartEvent sign d D) = 0 := by
  choose L hL hcover using
    (fun M : ℕ ↦
      exists_uniform_boundedDegenerateInnerChartEvent_relevant_grid_cover
        (D := D) hd sign (M : ℝ))
  let b : ℕ → ℕ → ENNReal := fun M k ↦
    ENNReal.ofReal
      (((25 : ℝ) * d * 5 ^ d * 3 ^ d *
        ((d : ℝ) * L M) ^ (d + 1)) * ((k : ℝ) + 1)⁻¹)
  apply
    measure_degenerateInnerChartEvent_eq_zero_of_bounded_shrinking_bounds
      sign b
  · intro M
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
        atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    let K : ℝ :=
      (25 : ℝ) * d * 5 ^ d * 3 ^ d *
        ((d : ℝ) * L M) ^ (d + 1)
    have hreal : Tendsto (fun k : ℕ ↦
        K * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (nhds (K * 0)) :=
      tendsto_const_nhds.mul hinv
    have henn := ENNReal.tendsto_ofReal hreal
    simpa [b, K, one_div] using henn
  · intro M k
    calc
      law (d + 1) D (boundedDegenerateInnerChartEvent sign d D M)
          ≤ law (d + 1) D
            (boundedDegenerateInnerChartRelevantGridEvent sign d D
              M (L M) (d + k + 1)) :=
        measure_mono (hcover M (d + k + 1) (by omega))
      _ ≤ b M k := by
        simpa [b] using
          boundedDegenerateInnerChartEvent_measure_le_inverse
            hd hD hEven hsign M (L M) (hL M) k

/-- The two rational-chart critical-point regularity condition holds almost surely under
the Kostlan law. -/
theorem ae_kostlan_regularInnerChartCriticalPoints
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D) :
    ∀ᵐ G ∂(law (d + 1) D), HasRegularInnerChartCriticalPoints G :=
  ae_regularInnerChartCriticalPoints_of_null
    (measure_degenerateInnerChartEvent_eq_zero hd hD hEven
      (sign := 1) (by norm_num))
    (measure_degenerateInnerChartEvent_eq_zero hd hD hEven
      (sign := -1) (by norm_num))


/-- The almost-sure regularity and frozen-Gaussian estimates assemble the concrete detector
at every fixed Bombieri--Weyl weight. -/
theorem nonempty_hasConcreteTwoChartDetectorEstimate
    {d D q : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D) :
    Nonempty (HasConcreteTwoChartDetectorEstimate d D q) := by
  obtain ⟨Cplus, hCplus, hplus⟩ :=
    exists_expected_weighted_chartDetector_le
      (q := q) hd hD hEven (sign := 1) (by norm_num)
  obtain ⟨Cminus, hCminus, hminus⟩ :=
    exists_expected_weighted_chartDetector_le
      (q := q) hd hD hEven (sign := -1) (by norm_num)
  refine ⟨{
    dimension_pos := hd
    C := Cplus + Cminus
    eps0 := 1 / 16
    C_pos := add_pos hCplus hCminus
    eps0_pos := by norm_num
    regularCriticalPoints :=
      ae_kostlan_regularInnerChartCriticalPoints hd hD hEven
    expected_weighted_plus_le := ?_
    expected_weighted_minus_le := ?_ }⟩
  · intro eps heps heps0 j
    have hscale : detectorScale j ≤ 1 := by
      unfold detectorScale
      exact inv_le_one_of_one_le₀ (by norm_num)
    calc
      (∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
        chartRegularZeroDetector (chartGradient 1) (chartJacobian 1)
          (chartMinStretch 1) eps j G ∂(law (d + 1) D))
          ≤ ENNReal.ofReal (Cplus * eps ^ 2) := by
            simpa [chartRegularZeroDetector] using
              hplus (detectorScale j) eps (detectorScale_pos j)
                hscale heps heps0
      _ ≤ ENNReal.ofReal ((Cplus + Cminus) * eps ^ 2) :=
        ENNReal.ofReal_le_ofReal (by
          nlinarith [hCminus.le, sq_nonneg eps])
  · intro eps heps heps0 j
    have hscale : detectorScale j ≤ 1 := by
      unfold detectorScale
      exact inv_le_one_of_one_le₀ (by norm_num)
    calc
      (∫⁻ G, ENNReal.ofReal (G.bwNorm ^ q) *
        chartRegularZeroDetector (chartGradient (-1)) (chartJacobian (-1))
          (chartMinStretch (-1)) eps j G ∂(law (d + 1) D))
          ≤ ENNReal.ofReal (Cminus * eps ^ 2) := by
            simpa [chartRegularZeroDetector] using
              hminus (detectorScale j) eps (detectorScale_pos j)
                hscale heps heps0
      _ ≤ ENNReal.ofReal ((Cplus + Cminus) * eps ^ 2) :=
        ENNReal.ofReal_le_ofReal (by
          nlinarith [hCplus.le, sq_nonneg eps])

/-- The two detector weights required by normalization are unconditional. -/
theorem hasRequiredConcreteTwoChartDetectorEstimates
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D) :
    HasRequiredConcreteTwoChartDetectorEstimates d D :=
  ⟨nonempty_hasConcreteTwoChartDetectorEstimate
      (q := 0) hd hD hEven,
    nonempty_hasConcreteTwoChartDetectorEstimate
      (q := 4) hd hD hEven⟩


/-- The weighted detector inputs consumed by the exponent-five tail assembly are therefore
available with no probabilistic assumptions. -/
theorem hasRequiredLocalWeightedDetectorEstimates
    {d D : ℕ} (hd : 0 < d) (hD : 2 ≤ D) (hEven : Even D) :
    HasRequiredLocalWeightedDetectorEstimates (d + 1) D :=
  hasRequiredLocalWeightedDetectorEstimates_of_twoChart
    (hasRequiredLocalTwoChartWeightedDetectorEstimates_of_c1
      (hasRequiredLocalTwoChartC1DetectorEstimates_of_analyticData
        (hasRequiredLocalTwoChartC1DetectorAnalyticData_of_concrete
          (hasRequiredConcreteTwoChartDetectorEstimates hd hD hEven))))

/-- In the public range `n ≥ 3`, the two detector weights are available directly in the
ambient-dimension parameterization used by the averaging theorem. -/
theorem hasRequiredLocalWeightedDetectorEstimates_of_three_le
    {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hEven : Even D) :
    HasRequiredLocalWeightedDetectorEstimates n D := by
  have hd : 0 < n - 1 := by omega
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    (hasRequiredLocalWeightedDetectorEstimates (d := n - 1) hd hD hEven)

/-- The local `q = 0, 4` small-Hessian tails needed for normalization are unconditional in
the public dimension and degree range. -/
theorem hasRequiredLocalLIntegralSmallHessianTails_of_three_le
    {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hEven : Even D) :
    HasRequiredLocalLIntegralSmallHessianTails n D :=
  hasRequiredLocalLIntegralSmallHessianTails_of_detectorEstimates
    (hasRequiredLocalWeightedDetectorEstimates_of_three_le hn hD hEven)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
