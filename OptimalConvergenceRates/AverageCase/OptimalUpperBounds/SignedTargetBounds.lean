import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTargetStop
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFrameCoverage

/-! The necessary stop in the actual signed chart. Enlarging the chart by a
fixed factor covers the original physical cap. The sixth-order remainder in
normalized units costs a constant times (r/(a √A j³))². -/

noncomputable section
open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_frame_dilate {s j dil : ℝ} (hs : 0 < s) (hj : 0 < j) (hdil : 0 < dil) (e : ℝ) (z : Fin 2 → ℂ) :
    complexFrame (signedChartFrame (mul_pos hdil hs).ne' hj.ne' e) z =
      complexFrame (signedChartFrame hs.ne' hj.ne' e) ((dil : ℂ) • z) := by
  rw [signedChartFrame_complex,signedChartFrame_complex]
  ext i
  fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem signed_target_bounds {M t Q G Z W : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (hQ : 0 ≤ Q)
    (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) :
    ∃ B₀ C D : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < D ∧
      ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
        {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
        1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
        let τ := C*(r/a)/(Real.sqrt A*j^3)
        τ ≤ 1 → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
        HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
        (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
          ((∀ (i : Fin 5) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) i| ≤ D) ∧
            ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 5| ≤ D*τ) ∨
            ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
              (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨R₀,B₀,A₀,hR₀,hB₀,hA₀,H⟩ := sampled_target_stop
  have hG₀ := zero_lt_one.trans_le hG
  let dil := max 1 (Q*G/R₀)
  have hdil₁ : 1 ≤ dil := le_max_left ..
  have hdil := zero_lt_one.trans_le hdil₁
  have hcover := (div_le_iff₀ hR₀).mp (le_max_right .. : Q*G/R₀ ≤ dil)
  let c₁ := 2*dil*G/t
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let C := max 1 (2*c₁*Z)
  have hC₁ : 1 ≤ C := le_max_left ..
  have hC := zero_lt_one.trans_le hC₁
  let d₁ := 1+dil^4*W+2*M*c₁^6
  have hd₁ : 0 < d₁ := by dsimp [d₁]; positivity
  refine ⟨B₀,C,A₀*d₁,hB₀,hC,mul_pos hA₀ hd₁,?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S r j A hr hj hA e hPr he hZ' τ hτ₁ q hq hfour
  let σ := r/a
  let s := r/(a*j)
  let ν := a^4/(A*r^4)
  have hσ : 0 < σ := div_pos hr ha
  have hs : 0 < s := div_pos hr (mul_pos ha hj)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hA' := Real.sqrt_pos.mpr hA
  have hA₂ := Real.sq_sqrt hA.le
  let L : NNReal := ⟨(c₁*s)⁻¹,(inv_pos.mpr (mul_pos hc₁ hs)).le⟩
  have hL₀ : 0 < (L:ℝ) := inv_pos.mpr (mul_pos hc₁ hs)
  have hτ : 0 < τ := div_pos (mul_pos hC hσ) (mul_pos hA' (pow_pos hj 3))
  have hcs : 2*c₁*s ≤ τ := by
    change 2*c₁*(r/(a*j)) ≤ C*(r/a)/(Real.sqrt A*j^3)
    apply (le_div_iff₀ (mul_pos hA' (pow_pos hj 3))).mpr
    have H' := (mul_le_mul_of_nonneg_left hZ' (show 0 ≤ 2*c₁ by positivity)).trans (le_max_right .. : 2*c₁*Z ≤ C)
    convert mul_le_mul_of_nonneg_right H' hσ.le using 1 <;> dsimp [σ] <;> field_simp <;> ring
  have hτL : 1/τ ≤ (L:ℝ)/2 := by
    change 1/τ ≤ (c₁*s)⁻¹/2
    rw [inv_eq_one_div,div_div,div_le_div_iff₀ hτ (by positivity)]
    linarith
  have hL : 2 ≤ (L:ℝ) := by linarith [(one_le_div hτ).mpr hτ₁]
  let T := signedChartFrame (mul_pos hdil hs).ne' hj.ne' e
  let E := (dil : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  let q' := q.compContinuousLinearMap E
  let g (z : Fin 2 → ℂ) := (ν : ℂ)*S.b (complexFrame T z)
  have hg : g = S.signedProfile hr hj A e ∘ E := by
    funext z
    change (ν:ℂ)*S.b (complexFrame T z) = (ν:ℂ)*S.b _
    rw [signed_frame_dilate hs hj hdil]
    rfl
  have hq' : HasFPowerSeriesAt g q' 0 := by
    rw [hg]
    exact (show HasFPowerSeriesAt (S.signedProfile hr hj A e) q (E 0) by simpa using hq).compContinuousLinearMap
  have hscale (v : Fin 2 → ℝ) (k : ℕ) :
      |directionalCoeff q' (realSlice v) k| = |directionalCoeff q (realSlice v) k| *dil^k := by
    change |directionalCoeff q ((dil:ℂ) • realSlice v) k| = _
    rw [directionalCoeff_smul,abs_mul,abs_pow,abs_of_pos hdil]
  have htail : 2*(ν*M)/(L:ℝ)^6 ≤ d₁*τ^2 := by
    have H' : 2*M*c₁^6 ≤ d₁*C^2 := by
      apply le_trans _ (le_mul_of_one_le_right hd₁.le (one_le_pow₀ hC₁))
      dsimp [d₁]
      linarith [mul_nonneg (pow_nonneg hdil.le 4) hW]
    have hf : 0 < (σ/(Real.sqrt A*j^3))^2 := pow_pos (by positivity) 2
    convert mul_le_mul_of_nonneg_right H' hf.le using 1
    · change 2*(ν*M)/((c₁*s)⁻¹)^6 = 2*M*c₁^6*(σ/(Real.sqrt A*j^3))^2
      dsimp [s,ν,σ]
      field_simp
      rw [hA₂]
      <;> ring
    · dsimp [τ,σ]
      ring
  have hin (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ L) : ‖complexFrame T z‖ < t := by
    have HH := (signedChartFrame_norm (mul_pos hdil hs) hj e z).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left he (mul_pos hdil hs).le) hz (norm_nonneg _) (by positivity))
    have hid : dil*s*G*(L:ℝ) = t/2 := by
      change dil*s*G*(c₁*s)⁻¹ = t/2
      dsimp [c₁]
      field_simp
    exact HH.trans_lt (hid.trans_lt (by linarith))
  have hout (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ Q*(P.r/a)) : ‖complexFrame T.symm z‖ ≤ R₀ := by
    rw [hPr] at hz
    apply signedChartFrame_covers (mul_pos hdil hs) hj e _ _ z hz
    · have h' := (mul_le_mul_of_nonneg_left (show 1+|e| ≤ G by linarith) hQ).trans hcover
      convert mul_le_mul_of_nonneg_right h' hσ.le using 1 <;> dsimp [s,σ] <;> field_simp <;> ring
    · have h' := (mul_le_mul_of_nonneg_left (show j ≤ G by linarith [abs_nonneg e]) hQ).trans hcover
      have hh := mul_le_mul_of_nonneg_right h' hs.le
      convert hh using 1 <;> dsimp [s] <;> field_simp <;> ring
  rcases H S hM T hν hd₁.le hτ hτ₁ hL hτL htail hin hout q' hq' (fun v hv ↦ by
    rw [hscale]
    apply (mul_le_mul_of_nonneg_right (hfour v hv) (pow_nonneg hdil.le 4)).trans
    dsimp [d₁]
    nlinarith only [mul_nonneg hM (pow_nonneg hc₁.le 6)]) with hl | hsuccess
  · have hh (v : Fin 2 → ℝ) (k : ℕ) : |directionalCoeff q (realSlice v) k| ≤ |directionalCoeff q' (realSlice v) k| := by
      rw [hscale]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hdil₁)
    exact Or.inl ⟨fun i v hv ↦ (hh v i).trans (hl.1 i v hv),fun v hv ↦ (hh v 5).trans (hl.2 v hv)⟩
  · exact Or.inr (by simpa only [hPr] using hsuccess)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
