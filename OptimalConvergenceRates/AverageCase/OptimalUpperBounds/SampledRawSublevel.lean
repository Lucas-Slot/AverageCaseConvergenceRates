import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSectionSublevel

/-! # Exact physical sublevels of a sampled stationary profile

The search uses the original hard Hessian and the exact soft tilt. Its variables
are physical displacements, so separate sampled normalizations can test one common set. -/

noncomputable section

open Set Metric Complex OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
  {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
  {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)

private theorem hard_window_metric (hd : 3 ≤ 2 * d) (w : Fin (1 + h) → ℝ) :
    let T := physicalHardScale hδ.ne' S.N
    let g := packedFlagJet (h := h) (fullProjectiveJet p U F).val
    let z := 2 / (δ ^ 2 * a ^ 4) * fderiv ℝ (fderiv ℝ g) 0 (0, T w) (0, T w)
    ‖w‖ ^ 2 ≤ z ∧ z ≤ (2 * ((1 + h : ℕ) : ℝ) + 1) * ‖w‖ ^ 2 := by
  intro T g z
  have hh := (sampled_packed_jet_rows hd S).1 (0, w) (0, w)
  rw [realBlockSlice_hard, physicalBlockScale_hard] at hh
  change fiberHessian S.f 0 (realSlice w) (realSlice w) = (z : ℂ) at hh
  simpa only [hh, ofReal_re] using hard_metric_bounds _ S.hessian_bound w

private theorem soft_window_value (hd : 1 ≤ 2 * d) (x v : Fin 2 → ℝ) (w : Fin (1 + h) → ℝ)
    (hz : max ‖x‖ ‖w‖ < R) (hv : max ‖v‖ ‖w‖ ≤ R)
    (he : physicalTiltMultiplier d p (U (physicalBlockPoint ha.ne' hδ.ne' S.N v w)) • v = x) :
    flagPullback S.f S.I x w = 2 / (δ ^ 2 * a ^ 4) *
      (affineProjectiveValue F (p + U (physicalBlockPoint ha.ne' hδ.ne' S.N v w)) -
        spherePolyMin F.toMvPolynomial) := by
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  have heq := physical_tilt_multiplier hd p (E.trans U) v w
  dsimp only at heq
  change physicalTiltMultiplier d p ((E.trans U) (packFlagReal v w)) • v = x at he
  rw [he] at heq
  have hI := (S.inverse _ (mem_ball_zero_iff.mpr ((packFlagReal_norm x w).trans_lt hz))).2.2.2
    _ (mem_closedBall_zero_iff.mpr ((packFlagReal_norm v w).trans_le hv)) heq
  rw [flagPullback_real _ _ _ _ _ hI.symm, S.physical_value, ofReal_re]

private theorem soft_window_attained (hd : 1 ≤ 2 * d) (x : Fin 2 → ℝ) (w : Fin (1 + h) → ℝ)
    (hz : max ‖x‖ ‖w‖ < R) :
    ∃ v : Fin 2 → ℝ, ‖v‖ ≤ 8 * max ‖x‖ ‖w‖ ∧
      physicalTiltMultiplier d p (U (physicalBlockPoint ha.ne' hδ.ne' S.N v w)) • v = x ∧
      flagPullback S.f S.I x w = 2 / (δ ^ 2 * a ^ 4) *
        (affineProjectiveValue F (p + U (physicalBlockPoint ha.ne' hδ.ne' S.N v w)) -
          spherePolyMin F.toMvPolynomial) := by
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let z := realSlice (packFlagReal x w)
  obtain ⟨hn, he, hr, _⟩ := S.inverse z
    (mem_ball_zero_iff.mpr ((packFlagReal_norm x w).trans_lt hz))
  obtain ⟨v, w', hw'⟩ := packFlagProduct_symm_real (S.I z) (hr (fun _ ↦ rfl))
  have hi : S.I z = realSlice (packFlagReal v w') :=
    ((packFlagProduct h).apply_symm_apply _).symm.trans
      ((congrArg (packFlagProduct h) hw').trans (packFlagProduct_real v w'))
  rw [hi] at he hn
  obtain ⟨hsoft, rfl⟩ := packFlagReal_injective
    ((physical_tilt_multiplier hd p (E.trans U) v w').symm.trans he)
  rw [packFlagReal_norm, show ‖z‖ = max ‖x‖ ‖w'‖ from packFlagReal_norm x w'] at hn
  refine ⟨v, (le_max_left ..).trans hn, hsoft, ?_⟩
  rw [flagPullback_real _ _ _ _ _ hi, S.physical_value, ofReal_re]

/-- At protected soft points the physical sublevel test measures the actual stationary value.
Its two cutoffs can be chosen uniformly over a shell of preceding radii. -/
theorem SampledPlanarResidual.rawSectionSublevel_iff (hd : 3 ≤ 2 * d)
    (x : Fin 2 → ℝ) {k sc hc : ℝ} (hk : 0 ≤ k) (hx : ‖x‖ ≤ k) (hxt : ‖x‖ < t)
    (hkR : k < R) (hkH : k < H / 2) (hw : J * (P.r / a + ‖x‖) ^ 2 ≤ k)
    (hsc₁ : δ * a * (8 * k) ≤ sc) (hsc₂ : sc ≤ δ * a * R)
    (hhc₁ : (2 * ((1 + h : ℕ) : ℝ) + 1) * (J * (P.r / a + ‖x‖) ^ 2) ^ 2 ≤
      2 / (δ ^ 2 * a ^ 4) * hc) (hhc₂ : 2 / (δ ^ 2 * a ^ 4) * hc ≤ k ^ 2) (b : ℝ) :
    let m := 2 / (δ ^ 2 * a ^ 4)
    let g := packedFlagJet (h := h) (fullProjectiveJet p U F).val
    rawSectionSublevel p U F (fderiv ℝ (fderiv ℝ g) 0) ((δ * a) • x) sc hc b ↔
      (S.b (realSlice x)).re ≤ m * (b - spherePolyMin F.toMvPolynomial) := by
  intro m g
  let L := physicalBlockScale ha.ne' hδ.ne' S.N
  let E := physicalHardScale hδ.ne' S.N
  have hm : 0 < m := by dsimp [m]; positivity
  have hda : 0 < δ * a := mul_pos hδ ha
  have he (v : Fin 2 → ℝ) (w : Fin (1 + h) → ℝ) :
      flagRealPacking h (L (v, w)) = physicalBlockPoint ha.ne' hδ.ne' S.N v w :=
    (physical_packed_block ha.ne' hδ.ne' S.N (v, w)).symm
  constructor
  · rintro ⟨z, hs, hh, htilt, hval⟩
    obtain ⟨⟨v, w⟩, rfl⟩ := L.surjective z
    change ‖(δ * a) • v‖ ≤ sc at hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hda] at hs
    have hv := (mul_le_mul_iff_right₀ hda).mp (hs.trans hsc₂)
    have hmetric := (hard_window_metric S hd w).1
    have hsq := hmetric.trans ((mul_le_mul_of_nonneg_left hh hm.le).trans hhc₂)
    have hwb : ‖w‖ ≤ k := by nlinarith only [hsq, hk, norm_nonneg w]
    rw [he] at htilt hval
    change _ • ((δ * a) • v) = (δ * a) • x at htilt
    rw [smul_comm] at htilt
    have htilt' := (smul_right_injective _ hda.ne') htilt
    have hvalue := soft_window_value S (by omega) x v w
      ((max_le hx hwb).trans_lt hkR) (max_le hv (hwb.trans hkR.le)) htilt'
    exact (S.minimal x hxt w (hwb.trans_lt hkH)).trans (hvalue.le.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hval _) hm.le))
  · intro hb
    obtain ⟨w, hn, hh⟩ := S.attained x hxt
    have hw' := hn.trans hw
    obtain ⟨v, hv, heq, hval⟩ :=
      soft_window_attained S (by omega) x w ((max_le hx hw').trans_lt hkR)
    refine ⟨L (v, w), ?_, ?_, ?_, ?_⟩
    · change ‖(δ * a) • v‖ ≤ sc
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hda]
      exact (mul_le_mul_of_nonneg_left (hv.trans
        (mul_le_mul_of_nonneg_left (max_le hx hw') (by norm_num))) hda.le).trans hsc₁
    · apply (mul_le_mul_iff_right₀ hm).mp
      exact (hard_window_metric S hd w).2.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg w) hn 2) (by positivity)).trans hhc₁)
    · rw [he]
      change _ • ((δ * a) • v) = _
      rw [smul_comm, heq]
    · rw [he]
      rw [hh, hval] at hb
      exact (sub_le_sub_iff_right _).mp ((mul_le_mul_iff_right₀ hm).mp hb)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
