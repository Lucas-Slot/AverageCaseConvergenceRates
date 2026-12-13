import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DyadicQuarticShellHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedSampledQuarticBin
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedSampledFlagBox
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledQuarticBinGeometry

/-! The separated-shell integral in five fixed sampled coordinate systems.
Each large-chart estimate sees the true signed Taylor profile and the enlarged
flag box in the same frame. The five samplers are fixed before drawing a form. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def rotatedFlagParameters (h : ℕ) (i : Fin 5) (θ : PhysicalFlagSample h) : AffineParameters (3+h) :=
  rotateAffineParameters (softFlagRotation h (quarticTestRotation i)) (physicalFlagParameters θ)

theorem measurable_rotatedFlagParameters (h : ℕ) (i : Fin 5) : Measurable (rotatedFlagParameters h i) :=
  (continuous_rotateAffineParameters _).measurable.comp (continuous_physicalFlagParameters h).measurable

theorem rotated_dyadic_shell_height (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z Z' C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 < Z' ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      (∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
        let p := rotatedFlagParameters h i θ
        p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') ∧
      ∃ V₀ G A₀ ε D : ℝ, 1 ≤ G ∧ 0 < A₀ ∧ 0 < ε ∧ 0 ≤ D ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
        r/l ≤ ε → τ⁻¹ ≤ S → 0 < L → 800*L^2*(r/l) ≤ 1 → R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 3+2*(1+h)^2+((3+h)-2) ≤ N →
      ∀ g : Fin 5 → Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, (∀ i, Measurable (g i)) →
      (∀ (i : Fin 5) {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
        {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
        let p := rotatedFlagParameters h i θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → p = (frameParameters p.1 U).1 → ‖frameParameters p.1 U‖ ≤ Z' →
        P.r = r → l ≤ a → a ≤ 2*l →
        (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p.1 U F
          (derivativeSlotEmbedding (by omega) s)| ≤ C₀*jetWidth r a (slotKind s)) →
        ∀ T : SampledPlanarResidual F p.1 U P a δ ha hδ c B R t H J M Q V, ∀ (m n z : ℤ),
          let A := (2 : ℝ)^m
          let j := (2 : ℝ)^n
          let e := j*z
          let ρ := r/(a*j)/(Real.sqrt A*j^2)
          let raw := (movingRealRows (realChartValue T.b) 0).2.2
          let q := (movingRealRows (realChartValue (T.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2 : ℝ)^(m-2)) e)) 0).2.2
          (r/l)/800 ≤ A → A ≤ A₀ → 1+j+|e| ≤ G →
          SignedQuarticBin ((4 : ℝ) • raw) (signedWidthFloor L (r/l)) m n z →
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/L → (1/(16*L) < ρ ∨ q ∈ quarticNonfloorSet) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal (D*r^32) +
          (((3+h)+1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (v*(r^(6+4*h)*l^h/l^3)))⁻¹ *
            ∑ i, ∫⁻ z, g i z ∂μ.prod volume := by
  obtain ⟨Z, C₀, v, δ, τ, R, t, H, J, M, Q, V, hZ, hC₀, hv, hδ, hτ, hR, ht, hH, hJ, hM, hQ, hV,
    V₀, C₁, ε, D, hC₁, hε, hD, hmean⟩ := dyadic_quartic_shell_height_above_cutoff h d hd hK hc hB hY
  let Z₀ := max Z (Z^2)
  obtain ⟨Z₁,hZ₁,hrot⟩ := quartic_rotated_frames_bound h Z₀
  let Z' := max Z₀ Z₁
  obtain ⟨C',hC',hbox'⟩ := quartic_rotated_flag_box h d (by omega) hC₀ Z₀
  obtain ⟨R₁,hR₁,hsample⟩ := rotated_sampled_signed_bin h (c := c) hδ hR Z₀
  obtain ⟨G,hG,hgeometry⟩ := signed_bin_uniform_geometry hC₁.le
  let A₀ := C₁*(100*(M*(1/(t/2))^4))
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  refine ⟨Z,Z',C',v,δ/2,τ,R₁,t,2*H,2*J,4*M,4*Q,4*V,hZ,hZ₁.trans_le (le_max_right ..),
    hC',hv,half_pos hδ,hτ,hR₁,ht,by positivity,by positivity,by positivity,by positivity,by positivity,
    ?_,V₀,G,A₀,min ε 1,D,hG,hA₀,lt_min hε zero_lt_one,hD,?_⟩
  · intro i θ hθ
    obtain ⟨U,hpar,hU⟩ := conditionedCharts_frame hZ hθ.2
    let T := softFlagRotation h (quarticTestRotation i)
    refine ⟨T.trans U, ?_, (hrot i _ U hU).trans (le_max_right ..)⟩
    exact (congrArg (rotateAffineParameters T) hpar).trans (rotateAffineParameters_frame _ U T)
  · intro l r S R' V' L N hl hl₁ hr hr₁ hσ hS hL hscale hR' hV' hN g hg hlarge μ
    rw [← lintegral_finsetSum _ (fun i _ ↦ hg i)]
    apply hmean hl hl₁ hr hr₁ (hσ.trans (min_le_left ..)) hS hL hR' hV' hN _
      (Finset.measurable_fun_sum _ (fun i _ ↦ hg i))
    intro F θ U P a ha p hθ hF hpar hU hPr hla hal hbox S₀ q i m n z u A j e ρ hcut hcmp hSize
      hShear hBin _hgrid hρ hcase y hy hfail
    have hra : r ≤ a := ((div_le_one hl).mp (hσ.trans (min_le_right ..))).trans hla
    have hj : 0 < j := by dsimp [j]; positivity
    let T := softFlagRotation h (quarticTestRotation i)
    let U' := T.trans U
    have hp : rotatedFlagParameters h i θ = (frameParameters p.1 U').1 :=
      (congrArg (rotateAffineParameters T) hpar).trans (rotateAffineParameters_frame _ U T)
    have hU' := (hrot i _ U hU).trans (le_max_right Z₀ Z₁)
    obtain ⟨S',hb',hq'⟩ := hsample hd S₀ (hal.trans hl₁) hU ht hJ hM.le i
    have hraw : (4 : ℝ) • (movingRealRows (realChartValue S'.b) 0).2.2 = u := by
      rw [rotated_sampled_quartic_row S₀ ht i S' hb', smul_smul]
      norm_num
      rfl
    have htrue : (movingRealRows (realChartValue (S'.signedProfile hr hj ((2 : ℝ)^(m-2)) e)) 0).2.2 =
        shearBinQuartic u A j e := hq' hr hj m e
    have hη : (r/l)/2 ≤ ‖q‖ := calc
      _ = r/(2*l) := by ring
      _ ≤ r/a := div_le_div_of_nonneg_left hr.le ha hal
      _ ≤ _ := hcut.le
    obtain ⟨hamp, hwidth⟩ := hgeometry q i (div_pos hr hl) hL hscale hη m n z hcmp hShear hBin
    have hupper := sampled_quartic_norm_le S₀ ht hM.le
    have hdata := hBin
    obtain ⟨hA,_,_,_,_,_,_,_,_,_,hlo,hhi,hnorm⟩ := hdata
    have hle : A ≤ A₀ := hA.trans (hSize.trans (mul_le_mul_of_nonneg_left hupper hC₁.le))
    have hh := hlarge i hθ (hF.trans (le_max_left ..)) hp hU' hPr hla hal
      (hbox' hr.le hra F _ U hF hU hbox i) S' m n z hamp hle hwidth
    have hm := hh (hraw.symm ▸ hBin) (htrue.symm ▸ hlo) (htrue.symm ▸ hhi) (htrue.symm ▸ hnorm) hρ
      (hcase.imp_right fun he ↦ htrue.symm ▸ he) y hy hfail
    exact hm.trans
      (single_le_sum (f := fun i ↦ g i (F,θ)) (fun _ _ ↦ bot_le) (mem_univ i))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
