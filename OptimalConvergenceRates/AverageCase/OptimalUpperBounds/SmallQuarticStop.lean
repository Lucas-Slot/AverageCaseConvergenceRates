import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedTargetBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetCoefficientRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSlopeCoordinates

/-! When the true quartic is at most the parent resolution ratio, failure of
a local certificate places all twelve actual coefficients in a fixed box in
the small-amplitude chart. -/

noncomputable section
open Set Metric Complex
open scoped Topology ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_frame_isotropic {s : ℝ} (hs : 0 < s) (z : Fin 2 → ℂ) :
    complexFrame (signedChartFrame hs.ne' (one_ne_zero : (1:ℝ) ≠ 0) 0) z = (s:ℂ) • z := by
  rw [signedChartFrame_complex]
  ext i
  fin_cases i <;> simp [smul_eq_mul]

theorem slopeCoefficients_realChartValue_series {f : (Fin 2 → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0) (i : Fin 2) :
    slopeCoefficients (realChartValue f) 0 i = directionalCoeff p (realSlice (Pi.single i 1)) 1 := by
  let L := realSliceMap 2
  have hpL : HasFPowerSeriesAt f p (L 0) := by simpa only [map_zero] using hp
  have hf := hpL.hasFDerivAt.restrictScalars ℝ
  have H := reCLM.hasFDerivAt.comp (0 : Fin 2 → ℝ) (hf.comp 0 L.hasFDerivAt)
  change fderiv ℝ (reCLM ∘ (f ∘ L)) 0 _ = _
  rw [H.fderiv]
  rfl

theorem small_quartic_stop_with_slopes {M t Q W : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (hQ : 0 ≤ Q) (hW : 0 ≤ W) :
    ∃ B₀ ε D : ℝ, 0 < B₀ ∧ 0 < ε ∧ 0 < D ∧
      ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
        {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        {l r : ℝ} (hl : 0 < l) (hr : 0 < r), P.r=r → l ≤ a → r/l ≤ ε →
        ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt S.b q 0 →
          (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W*(r/l)) →
            ((∀ i, |(binaryComplexRow i (S.signedProfile hr zero_lt_one (r/l) 0) 0).re| ≤ D) ∧
              ∀ i, |slopeCoefficients (realChartValue (S.signedProfile hr zero_lt_one (r/l) 0)) 0 i| ≤ D) ∨
            ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
              (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,D,hB₀,hC,hD,H⟩ := signed_target_bounds (G := 2) hM ht hQ (by norm_num) zero_lt_one hW
  let ε := min 1 (C^2)⁻¹
  have hε : 0 < ε := lt_min zero_lt_one (inv_pos.mpr (pow_pos hC 2))
  refine ⟨B₀,ε,16^4*(5*81*D),hB₀,hε,by positivity,?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S l r hl hr hPr hla hsmall q hq hfour
  let A := r/l
  let s := r/a
  let ν := a^4/(A*r^4)
  have hA : 0 < A := div_pos hr hl
  have hs : 0 < s := div_pos hr ha
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hA₁ : A ≤ 1 := hsmall.trans (min_le_left ..)
  have hA₂ := Real.sq_sqrt hA.le
  have hpos := Real.sqrt_pos.mpr hA
  have hτ : C*s/Real.sqrt A ≤ 1 := by
    have hcA : A*C^2 ≤ 1 := (le_div_iff₀ (pow_pos hC 2)).mp (by
      simpa only [one_div] using hsmall.trans (min_le_right ..) : A ≤ 1/C^2)
    have hcA' : (C*Real.sqrt A)^2 ≤ 1 := by rw [mul_pow,hA₂]; linarith only [hcA]
    have hh : C*Real.sqrt A ≤ 1 := by nlinarith only [hcA',sq_nonneg (C*Real.sqrt A-1)]
    have hsA : s ≤ A := div_le_div_of_nonneg_left hr.le hl hla
    apply (div_le_one hpos).mpr
    apply (mul_le_mul_of_nonneg_left hsA hC.le).trans
    calc C*A = (C*Real.sqrt A)*Real.sqrt A := by rw [mul_assoc,←pow_two,hA₂]
         _ ≤ _ := mul_le_of_le_one_left hpos.le hh
  let E := (s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)
  let q' := (ν : ℂ) • q.compContinuousLinearMap E
  let g := S.signedProfile hr zero_lt_one A 0
  have hg : g = (ν:ℂ) • (S.b ∘ E) := by
    funext z
    change (ν:ℂ)*S.b _ = (ν:ℂ)*S.b _
    congr 2
    simpa only [E,s,mul_one,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] using signed_frame_isotropic hs z
  have hq' : HasFPowerSeriesAt g q' 0 := by
    rw [hg]
    exact ((show HasFPowerSeriesAt S.b q (E 0) by simpa using hq).compContinuousLinearMap (u := E)).const_smul
  have hfour' (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |directionalCoeff q' (realSlice v) 4| ≤ W := by
    have he : directionalCoeff q' (realSlice v) 4 = ν*(directionalCoeff q (realSlice v) 4*s^4) := by
      change ((ν:ℂ) * q 4 (fun _ ↦ (s:ℂ) • realSlice v)).re = _
      rw [Complex.re_ofReal_mul]
      exact congrArg (ν*·) (directionalCoeff_smul q (realSlice v) 4 s)
    rw [he,abs_mul,abs_mul,abs_pow,abs_of_pos hν,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfour v hv) (pow_nonneg hs.le 4)) hν.le).trans_eq
      (by dsimp [ν,s,A]; field_simp)
  have hsqrt : Real.sqrt A ≤ 1 := by nlinarith only [hA₂,hA₁,sq_nonneg (Real.sqrt A-1)]
  rcases H S hr zero_lt_one hA 0 hPr (by norm_num) (by simpa using hsqrt)
    (by simpa only [one_pow,mul_one] using hτ) q' hq' hfour' with hh | hex
  · left
    constructor
    · apply target_coefficient_rows hq' _ hD.le hh.1
      have he : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), ‖s • x‖ < t := by
        have hball : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), s • x ∈ ball 0 t :=
          (show Continuous (fun x : Fin 2 → ℝ ↦ s • x) by fun_prop).continuousAt
            (isOpen_ball.mem_nhds (by simpa using ht : s • (0 : Fin 2 → ℝ) ∈ ball 0 t))
        exact hball.mono fun _ hx ↦ mem_ball_zero_iff.mp hx
      filter_upwards [he] with x hx
      have h := (Complex.nonneg_iff.mp (S.nonnegative (s • x) hx)).2.symm
      rw [hg]
      change ((ν:ℂ)*S.b ((s:ℂ) • realSlice x)).im=0
      rw [show (s:ℂ) • realSlice x = realSlice (s • x) by ext i; simp [realSlice,smul_eq_mul]]
      simp [Complex.mul_im,h]
    · intro i
      rw [slopeCoefficients_realChartValue_series hq']
      have h := hh.1 (1 : Fin 5) (Pi.single i 1) (by simp [Pi.norm_single])
      exact h.trans (by nlinarith only [hD.le])
  · exact Or.inr hex

theorem small_quartic_stop {M t Q W : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (hQ : 0 ≤ Q) (hW : 0 ≤ W) :
    ∃ B₀ ε D : ℝ, 0 < B₀ ∧ 0 < ε ∧ 0 < D ∧
      ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
        {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        {l r : ℝ} (hl : 0 < l) (hr : 0 < r), P.r=r → l ≤ a → r/l ≤ ε →
        ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt S.b q 0 →
          (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W*(r/l)) →
            (∀ i, |(binaryComplexRow i (S.signedProfile hr zero_lt_one (r/l) 0) 0).re| ≤ D) ∨
            ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
              (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, ε, D, hB₀, hε, hD, H⟩ := small_quartic_stop_with_slopes hM ht hQ hW
  refine ⟨B₀, ε, D, hB₀, hε, hD, ?_⟩
  intro h d a δ c B R H₀ J V ha hδ p U F P S l r hl hr hPr hla hsmall q hq hfour
  exact (H S hl hr hPr hla hsmall q hq hfour).imp_left And.left

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
