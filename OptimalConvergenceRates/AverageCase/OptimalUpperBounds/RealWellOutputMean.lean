import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealCriticalMean

/-! The nonlinear Taylor windows and both affine slopes at one or two
real wells. The two vertex-thickening widths appear in independent
coordinates and give precisely the square of the thickening radius. -/

noncomputable section

open Set Metric MeasureTheory Matrix Finset
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_quartic_weighted_mean {D b : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b)
    (F : (Fin 5 → ℝ) → RealWellSlice → ℝ≥0∞) (K : ℝ≥0∞)
    (hs : ∀ q z, F q z ≠ 0 → q ∈ shallowCriticalQuartics D b)
    (hc : ∀ q ∈ shallowCriticalQuartics D b, (∫⁻ z, F q z) ≤ K) :
    (∫⁻ q, ∫⁻ z, F q z) ≤ K*(ENNReal.ofReal (20*b)*ENNReal.ofReal ((6*D)^4)) := by
  let Q := shallowCriticalQuartics D b
  have he (q : Fin 5 → ℝ) : (∫⁻ z, F q z) ≤ Q.indicator (fun _ ↦ K) q := by
    by_cases h : q ∈ Q
    · rw [indicator_of_mem h]; exact hc q h
    · rw [indicator_of_notMem h]
      have hzero (z) : F q z=0 := by by_contra hn; exact h (hs q z hn)
      simp [hzero]
  apply (lintegral_mono he).trans
  rw [lintegral_indicator (measurableSet_shallowCriticalQuartics ..),setLIntegral_const]
  exact mul_le_mul_of_nonneg_left (volume_shallowCriticalQuartics hD hb) bot_le

theorem one_well_output_mean {D B P K R τ δ : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ)
    (F : (Fin 5 → ℝ) → RealWellSlice → ℝ≥0∞)
    (hF : ∀ q z, F q z ≠ 0 → ∃ e, ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 e D B τ ∧
      z.1 ∈ vertexStrip P δ (e 0) (e 1) ∧ z.2.1 ∈ realCubicWindow e (vertexNormal e) (B*τ^2) δ D D ∧
      F q z ≤ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum e (z.2.2.1,z.2.1,q) R|)) :
    (∫⁻ q, ∫⁻ z, F q z) ≤ ENNReal.ofReal
      (409600*P*D^2*(6*D)^4*(B+1)^2*B^4*K*δ^2*τ^13*(2*D+2*Real.log τ⁻¹)) := by
  classical
  let V := realHessianSlopeCost D B K τ
  let A := ENNReal.ofReal (128*P*D^2*(B*τ^2)*δ^2)
  have hl : 0 ≤ B*τ^2 := by positivity
  have hlog := Real.log_nonneg ((one_le_inv₀ hτ).mpr hτ₁)
  have h := real_quartic_weighted_mean hD hl F (10*(V*A)) (by
    intro q z hz; obtain ⟨e,he,_⟩ := hF q z hz; exact he.critical.2) (by
    intro q _
    let I := (quarticCriticalAxes q).filter (fun e ↦ e 0^2+e 1^2=1)
    let Z (e : Fin 2 → ℝ) := vertexStrip P δ (e 0) (e 1)
    let C (e : Fin 2 → ℝ) := realCubicWindow e (vertexNormal e) (B*τ^2) δ D D
    apply (real_well_finite_mean I q (F q) id Z C hD hB hK hτ hτ₁ A (R := R) ?_ ?_).trans
    · have hcard : I.card ≤ 10 := (card_filter_le ..).trans (quarticCriticalAxes_card q)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
    · intro e he
      have hu := (mem_filter.mp he).2
      have hv : (vertexNormal e 0)^2+(vertexNormal e 1)^2=1 := by change (-e 1)^2+e 0^2=1; linarith only [hu]
      have hd : (1:ℝ) ≤ |vertexDet e (vertexNormal e)| := by
        change 1 ≤ |e 0*e 0-e 1*(-e 1)|
        rw [show e 0*e 0-e 1*(-e 1)=1 by linarith only [hu],abs_one]
      refine ⟨hu,measurableSet_vertexStrip ..,realCubicWindow_measurable ..,?_⟩
      apply (mul_le_mul (realCubicWindow_volume hu hv zero_lt_one hd hl hδ hD hD) (vertexStrip_volume hP hδ hu) bot_le bot_le).trans_eq
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · intro z hz
      obtain ⟨e,he,hproj,hc,hH⟩ := hF q z hz
      exact ⟨e,mem_filter.mpr ⟨he.critical.1,he.unit⟩,hproj,hc,he,hH⟩)
  apply h.trans_eq
  dsimp only [V,A,realHessianSlopeCost]
  rw [show (10:ℝ≥0∞)=ENNReal.ofReal 10 by norm_num]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem two_well_output_mean {D B P K R τ δ s : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hδ : 0 ≤ δ) (hs : 0 < s)
    (F : (Fin 5 → ℝ) → RealWellSlice → ℝ≥0∞)
    (hF : ∀ q z, F q z ≠ 0 → ∃ e v, ShallowOutputWindows (z.2.2.1,z.2.1,q) z.2.2.2 e D B τ ∧
      v 0^2+v 1^2=1 ∧ v ∈ quarticCriticalAxes q ∧ s ≤ |vertexDet e v| ∧ ‖z.1‖ ≤ P ∧
      z.2.1 ∈ realCubicWindow e v (B*τ^2) δ D δ ∧
      F q z ≤ ENNReal.ofReal (K*τ^3/max τ |measuredTransverseMinimum e (z.2.2.1,z.2.1,q) R|)) :
    (∫⁻ q, ∫⁻ z, F q z) ≤ ENNReal.ofReal
      (512000*(2*P)^2*D*(6*D)^4*(B+1)^2*B^4*K*δ^2*τ^13*(2*D+2*Real.log τ⁻¹)/s^4) := by
  classical
  let V := realHessianSlopeCost D B K τ
  let A := ENNReal.ofReal (16*(B*τ^2)*D*δ^2/s^4*(2*P)^2)
  have hl : 0 ≤ B*τ^2 := by positivity
  have hlog := Real.log_nonneg ((one_le_inv₀ hτ).mpr hτ₁)
  have h := real_quartic_weighted_mean hD hl F (100*(V*A)) (by
    intro q z hz; obtain ⟨e,v,he,_⟩ := hF q z hz; exact he.critical.2) (by
    intro q _
    let U := quarticCriticalAxes q
    let I := (U ×ˢ U).filter (fun p ↦ p.1 0^2+p.1 1^2=1 ∧ p.2 0^2+p.2 1^2=1 ∧ s ≤ |vertexDet p.1 p.2|)
    let Z := closedBall (0 : Fin 2 → ℝ) P
    let C (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := realCubicWindow p.1 p.2 (B*τ^2) δ D δ
    apply (real_well_finite_mean I q (F q) Prod.fst (fun _ ↦ Z) C hD hB hK hτ hτ₁ A (R := R) ?_ ?_).trans
    · have hcard : I.card ≤ 100 := (card_filter_le ..).trans (by
        rw [card_product]; exact Nat.mul_le_mul (quarticCriticalAxes_card q) (quarticCriticalAxes_card q))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
    · intro p hp
      obtain ⟨he,hv,hd⟩ := (mem_filter.mp hp).2
      refine ⟨he,isClosed_closedBall.measurableSet,realCubicWindow_measurable ..,?_⟩
      rw [show volume Z=ENNReal.ofReal ((2*P)^2) from Real.volume_pi_closedBall _ hP]
      apply (mul_le_mul_of_nonneg_right (realCubicWindow_volume he hv hs hd hl hδ hD hδ) bot_le).trans_eq
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · intro z hz
      obtain ⟨e,v,he,hv,hvU,hd,hz',hc,hH⟩ := hF q z hz
      exact ⟨(e,v),mem_filter.mpr ⟨mem_product.mpr ⟨he.critical.1,hvU⟩,he.unit,hv,hd⟩,
        mem_closedBall_zero_iff.mpr hz',hc,he,hH⟩)
  apply h.trans_eq
  dsimp only [V,A,realHessianSlopeCost]
  rw [show (100:ℝ≥0∞)=ENNReal.ofReal 100 by norm_num]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
