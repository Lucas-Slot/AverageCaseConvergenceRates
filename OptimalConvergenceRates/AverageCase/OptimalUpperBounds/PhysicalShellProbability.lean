import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShellSlopeFiber
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationarySlopeUnits

/-! A one-power Gaussian gain over a fixed flag for true failed planar
stops on the same shell. Their selected points, hard normalizations,
stationary graphs and terminal radii may all depend on the objective. -/

noncomputable section
open Set Metric Complex MeasureTheory Finset
open scoped ENNReal ComplexOrder
open OptimalConvergenceRates.QuarticConvergence OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def FailedShellSection {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (l r δ : ℝ) (hδ : 0 < δ) (c B R t H J M Q V C : ℝ)
    (z : TiltPlane × (slopeComplement hd (softFlagEmbedding h) → ℝ)) : Prop :=
  ∃ (F : Form ((3+h)+1) (2*d)) (P : StoppingInput (3+h)) (a : ℝ) (ha : 0 < a),
    Nonempty (SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) ∧
    splitTiltJet (slopeIndexEquiv hd (softFlagEmbedding h)) (projectiveTaylorBlock le_rfl p U F) = z ∧
    P.r = r ∧ l ≤ a ∧ a ≤ 2*l ∧
    ¬ ∃ k ≤ 8, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0 C (k+2*(1+h)^2+((3+h)-2))

private theorem reflection_continuous {D r : ℝ} (hr : 0 < r) (hdr : r*D ≤ 1) {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ContinuousOn (fun u : Fin 2 → ℝ ↦ (f (realSlice (-(r • u)))).re) (closedBall 0 D) := by
  apply Complex.continuous_re.comp_continuousOn
  apply hf.continuousOn.comp
  · change ContinuousOn (fun u : Fin 2 → ℝ ↦ realSliceMap 2 (-(r • u))) _
    fun_prop
  · intro u hu
    rw [mem_closedBall_zero_iff,norm_realSlice_eq,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hr.le).trans hdr

theorem physical_shell_window_probability (h d : ℕ) (hd : 1 ≤ 2*d) {c B R t H J M Q V δ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (K : ℝ) :
    ∃ γ s₀ C A : ℝ, 0 < γ ∧ 0 < s₀ ∧ 0 < A ∧
      ∀ {l r b : ℝ}, 0 < l → l ≤ 1 → 0 < r → r/(γ*l) ≤ s₀ → 0 ≤ b →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ K →
      let j := softFlagEmbedding h
      let e := slopeIndexEquiv hd j
      let ρ := δ*r^3/(2*γ^4)
      ∀ (Y : Set (slopeComplement hd j → ℝ)), MeasurableSet Y →
      ∀ (E : Set (TiltPlane × (slopeComplement hd j → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ Y) → (∀ z ∈ E, ‖z.1‖ ≤ ρ*b) →
        (∀ z ∈ E, FailedShellSection hd p U l r δ hδ c B R t H J M Q V C z) →
        law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
          ≤ ENNReal.ofReal (A * ρ^2 * (r/(γ*l)) * b) * volume Y := by
  obtain ⟨γ,hγ,hγt,hγ₁,hpair⟩ := shell_slope_fiber h hJ hR ht hH
  let M' := 16*M+1
  have hM' : 0 ≤ M' := by dsimp [M']; positivity
  have hMM : 16*M ≤ M'^2 := by dsimp [M']; nlinarith [sq_nonneg M]
  obtain ⟨D,C₁,W,s₁,A,hD,hC₁,hW,hs₁,hA,hprob⟩ :=
    physical_tilt_window_probability (n := 3+h) (d := d) K hM' (mul_nonneg hV (pow_nonneg hγ.le 4)) hQ
  let s₀ := min 1 (min s₁ (min C₁⁻¹ D⁻¹))
  have hD₀ := zero_lt_one.trans_le hD
  have hs₀ : 0 < s₀ := lt_min zero_lt_one (lt_min hs₁ (lt_min (inv_pos.mpr hC₁) (inv_pos.mpr hD₀)))
  let C := max (2*B) (8*δ^2*max W (2*H^2))
  refine ⟨γ,s₀,C,A,hγ,hs₀,hA,?_⟩
  intro l r b hl hl₁ hr hrs hb p U hU j e ρ Y hY E hE he hslopes hfail
  let s := r/(γ*l)
  let m := 2/(δ^2*l^4)
  let α := m*(δ*l)*γ
  have hα : 0 < α := by dsimp [α,m]; positivity
  have hs : 0 < s := div_pos hr (mul_pos hγ hl)
  have hs₀' : s ≤ 1 := hrs.trans (min_le_left ..)
  have hr' : r ≤ γ*l := (div_le_one (mul_pos hγ hl)).mp hs₀'
  have hsmall := hrs.trans (min_le_right .. : s₀ ≤ min s₁ (min C₁⁻¹ D⁻¹))
  have hsmall' := hsmall.trans (min_le_right ..)
  have hCs : C₁*s ≤ 1 := by
    have H' := (le_div_iff₀ hC₁).mp (by simpa only [one_div] using hsmall'.trans (min_le_left ..) : s ≤ 1/C₁)
    linarith only [H']
  have hsD : s*D ≤ 1 := (le_div_iff₀ hD₀).mp (by simpa only [one_div] using hsmall'.trans (min_le_right ..))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρid : s^3/α = ρ := by dsimp [s,α,m,ρ]; field_simp <;> ring
  apply hprob hs (hsmall.trans (min_le_left ..)) hCs hρ.le hb p U hU _ e Y hY E hE he
  intro y hy
  by_cases hany : ∃ v, (v,y) ∈ E
  · obtain ⟨v₀,hv₀⟩ := hany
    obtain ⟨F₀,P₀,a,ha,⟨S₀⟩,hF₀,hr₀,hla,hal,_⟩ := hfail (v₀,y) hv₀
    let f₀ := shellResidual a l γ S₀.b
    have h₀ := S₀.shell_bounds hl hγ hγt hla hal hM
    obtain ⟨f,xcont,Htilt⟩ := stationary_slope_units hs hα f₀ v₀ (reflection_continuous hs hsD h₀.1)
    refine ⟨f,0,xcont,?_⟩
    intro v hv
    obtain ⟨F,P,a',ha',⟨S⟩,hF,hrP,hla',hal',hbad⟩ := hfail (v,y) hv
    let g := shellResidual a' l γ S.b
    have hg := S.shell_bounds hl hγ hγt hla' hal' hM
    let off := m*(spherePolyMin F₀.toMvPolynomial-spherePolyMin F.toMvPolynomial)
    have hpair' := hpair hd p U F₀ F hl ha ha' hδ S₀ S hla hal hla' hal'
      (hr₀ ▸ hr') (hrP ▸ hr') (by simpa only [hF,hF₀])
    have hh := Htilt v off g (by
      intro u hu
      have hn : ‖-(s • u)‖ ≤ 1 := by rw [norm_neg,norm_smul,Real.norm_of_nonneg hs.le]; exact (mul_le_mul_of_nonneg_left hu hs.le).trans hsD
      have H' := hpair' (-(s • u)) hn
      simpa only [g,f₀,α,m,off,hF,hF₀,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] using H')
    rw [hρid] at hh
    refine ⟨ρ⁻¹ • v,?_,hh.1,fun z ↦ g (-z),?_,?_,?_,?_,⟨off/s^4,hh.2⟩,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      calc _ ≤ ρ⁻¹*(ρ*b) := mul_le_mul_of_nonneg_left (hslopes (v,y) hv) (inv_nonneg.mpr hρ.le)
           _ = b := by field_simp
    · intro z hz
      exact (hg.1 (-z) (by simpa only [mem_closedBall_zero_iff,norm_neg] using hz)).comp (f := fun z ↦ -z) analyticAt_id.neg
    · intro z hz
      exact (hg.2.1 (-z) (by simpa only [mem_closedBall_zero_iff,norm_neg] using hz)).trans hMM
    · intro u hu
      simpa only [show realSlice (-u) = -realSlice u by ext i; simp [realSlice]] using hg.2.2.1 (-u) (by rwa [norm_neg])
    · intro u hu
      have HH := hg.2.2.2 (-u) (by rwa [norm_neg,hrP])
      simpa only [hrP,show realSlice (-u) = -realSlice u by ext i; simp [realSlice]] using HH
    · rintro ⟨k,hk,hcert⟩
      apply hbad
      have hcert' := S.shell_lift hl hγ (by simpa only [hrP] using hcert)
      refine ⟨k,hk,?_⟩
      rw [hrP] at hcert'
      apply hcert'.mono le_rfl (max_le_max le_rfl ?_)
      have hmass : (2/(δ^2*a'^4))⁻¹ ≤ 8*δ^2 := by
        have h₁ := pow_le_pow_left₀ ha'.le (hal'.trans (by linarith : 2*l ≤ 2)) 4
        rw [inv_div]
        nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg δ)]
      have h₁ : 1 ≤ (a'/l)^4 := one_le_pow₀ ((one_le_div hl).mpr hla')
      have h₂ : ((a'/l)^4)⁻¹*(s^4*W) ≤ W := by
        apply (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h₁)).trans
        exact mul_le_of_le_one_left hW.le (pow_le_one₀ hs.le hs₀')
      exact mul_le_mul hmass (max_le_max h₂ le_rfl) (le_max_of_le_right (by positivity)) (by positivity)
  · refine ⟨fun _ ↦ 0,0,continuousOn_const,?_⟩
    intro v hv
    exact (hany ⟨v,hv⟩).elim

theorem physical_shell_probability (h d : ℕ) (hd : 1 ≤ 2*d) {c B R t H J M Q V δ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (K : ℝ) :
    ∃ γ s₀ C A : ℝ, 0 < γ ∧ 0 < s₀ ∧ 0 < A ∧
      ∀ {l r b : ℝ}, 0 < l → l ≤ 1 → 0 < r → r/(γ*l) ≤ s₀ → 0 ≤ b →
      ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ K →
      let j := softFlagEmbedding h
      let e := slopeIndexEquiv hd j
      let ρ := δ*r^3/(2*γ^4)
      ∀ (w : slopeComplement hd j → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (E : Set (TiltPlane × (slopeComplement hd j → ℝ))), MeasurableSet E →
        (∀ z ∈ E, z.2 ∈ rectangularBox w) → (∀ z ∈ E, ‖z.1‖ ≤ ρ*b) →
        (∀ z ∈ E, FailedShellSection hd p U l r δ hδ c B R t H J M Q V C z) →
        law ((3+h)+1) (2*d) ((fun F ↦ splitTiltJet e (projectiveTaylorBlock le_rfl p U F)) ⁻¹' E)
          ≤ ENNReal.ofReal (A * (∏ i, 2*w i) * ρ^2 * (r/(γ*l)) * b) := by
  obtain ⟨γ,s₀,C,A,hγ,hs₀,hA,H⟩ := physical_shell_window_probability (c := c) (B := B) h d hd hδ hR ht hH hJ hM hQ hV K
  refine ⟨γ,s₀,C,A,hγ,hs₀,hA,?_⟩
  intro l r b hl hl₁ hr hrs hb p U hU j e ρ w hw E hE he hslopes hfail
  apply (H hl hl₁ hr hrs hb p U hU (rectangularBox w) measurableSet_Icc E hE he hslopes hfail).trans_eq
  rw [volume_rectangularBox w hw,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
