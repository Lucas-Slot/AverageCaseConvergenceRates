import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticGridGrowthMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialBinVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingVerticalFifthWindow

/-! # Physical mean on a prepared elliptic radial bin

The physical fifth derivative, exceptional slopes, and fine harmonic Taylor windows
are observed on the same form. The remaining deterministic hypotheses concern its
true fine coefficients, its growth disk and its local repair height. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_physical_cost (h : ℕ) {δ Do Df J P₀ T r l α j ℓ : ℝ}
    (hδ : 0 < δ) (ho : 0 ≤ Do) (hf : 0 ≤ Df) (hJ : 0 ≤ J) (hP : 0 ≤ P₀)
    (hT : 0 < T) (hr : 0 < r) (hl : 0 < l) (hα : 0 < α) (hj : 0 < j) (hℓ : 0 < ℓ) :
    let τ := T*ℓ*r/(l*α*j^3)
    let coef := 2*δ^2*Do*((2^12*δ^14)⁻¹*2)*(δ^2/4)*Df*(8*π*(2*P₀+1)^2)*J*T^14
    ENNReal.ofReal (2*δ^2*α^2*r^4*ℓ^4*τ) *
      ((signedJointDensity Do δ r j (α^2) ℓ *
        (ENNReal.ofReal (Df*r^(4+4*h)*l^(11+h)*(α*j^2)*(1+|log r|)) *
          ENNReal.ofReal (ℓ^10))) * ENNReal.ofReal (8*π*(2*P₀+1)^2*(J*τ^13))) =
      ENNReal.ofReal (coef*((r^(6+4*h)*l^h/l^3)*r^32)*α^17*j^14*(ℓ/j)^34*(1+|log r|)) := by
  intro τ coef
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  unfold signedJointDensity
  rw [← ENNReal.ofReal_ofNat (n := 2)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [τ,coef]
  rw [pow_add r 4,pow_add l 11,pow_add r 6]
  field_simp
  <;> ring

set_option maxHeartbeats 850000 in
/-- A measurable majorant for the physical height at a fixed outer restart point and
radial bin. The two-dimensional center mesh has already been summed. -/
theorem physical_elliptic_radial_bin_mean (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G Z C₀ A₀ X P₀ D K T₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀) (hX : 0 ≤ X) (hP₀ : 0 ≤ P₀)
    (hD : 0 < D) (hK : 0 < K) (hT₀ : 0 < T₀)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ {l r j α ℓ ρ Δ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < α → 0 < ℓ → 0 < ρ → 0 < Δ → Δ ≤ 1 →
      r ≤ α*j^2 → α*j^2 ≤ A₀ →
    ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ x₀ : Fin 2 → ℝ, ‖x₀‖+ℓ*(P₀+K*ρ) ≤ X →
    let τ := T₀*ℓ*r/(l*α*j^3)
    K*τ*ρ^3 ≤ 1 → ∀ bin : EllipticRadialBin, bin.admissible K τ ρ → ∀ frame : EllipticCubicFrame D,
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T *
        ENNReal.ofReal (C*((r^(6+4*h)*l^h/l^3)*r^32)*α^17*j^14*(ℓ/j)^34*(1+|log r|)) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z → (r/a)/(α*j^3) ≤ η →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        let f := realChartValue (S.signedProfile hr hj (α^2) e)
        let q := (movingRealRows f 0).2.2
        leading.val ≤ q 0 → ‖q‖ ≤ 24 → ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 3+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
        ∀ z ∈ ellipticCenterGrid P₀ Δ, let F₀ := microProfile f (x₀+ℓ • ![z.1,z.2]) ℓ
        (fun i ↦ binaryTaylorRow i F₀ 0) ∈ bin.window frame K τ ρ Δ →
        ‖WithLp.toLp 2 (slopeCoefficients F₀ 0)‖ ≤ bin.slopeRadius K τ ρ →
        ¬HasQuadraticGrowth (fun v ↦ F₀ (WithLp.ofLp v)) (tiltSamplingDisk (K*ρ)) (K*τ*ρ^3) 0 →
        y ≤ (2*δ^2*α^2*r^4*ℓ^4*τ)*(K*ρ^5) → ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  let hd' : 4 ≤ 2*d := by omega
  obtain ⟨ηo,Do,hηo,ho,Hobs⟩ :=
    moving_elliptic_grid_growth_mean h d hd' (c := c) hδ hR ht hH hJ hM hX Z V
  obtain ⟨ηf,V₀,Df,hηf,hf,Hf⟩ :=
    moving_vertical_fifth_window h d hd (c := c) (B := B) (H := H) hδ hR ht hJ hM hQ hV hG
      hZ hC₀ hA₀ leading
  obtain ⟨Jw,hJw,Hcost⟩ := EllipticRadialBin.window_cost hD hK
  let C := 2*δ^2*Do*((2^12*δ^14)⁻¹*2)*(δ^2/4)*Df*(8*π*(2*P₀+1)^2)*Jw*T₀^14
  refine ⟨min ηo ηf,V₀,C,lt_min hηo hηf,by dsimp only [C]; positivity,?_⟩
  intro l r j α ℓ ρ Δ hl hl₁ hr hr₁ hj hα hℓ hρ hΔ hΔ₁ hrh hscale e he hσ hsc x₀ hx₀ τ hκ₁
    bin hb frame Θ _ ν _ T hT p hp hframe
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hαr : sqrt (α^2) = α := sqrt_sq hα.le
  let height := α*j^2
  obtain ⟨W,hW,hvol,Hwin⟩ := Hf hl hr (hr₁.trans (by norm_num)) hj (sq_pos_of_pos hα)
    (show 0 < height by dsimp only [height]; positivity) hrh (by rw [hαr]) (by rwa [hαr])
    (hσ.trans (min_le_right ..)) e he p hp
  obtain ⟨g,hg,hint,Hg⟩ := Hobs hl hl₁ hr hr₁ hj (sq_pos_of_pos hα) hℓ
    (mul_nonneg hK.le hρ.le) (bin.slopeRadius_nonneg hK.le hτ.le hρ.le)
    (show 0 < K*τ*ρ^3 by positivity) hκ₁ hP₀ hΔ hΔ₁
    (show 0 ≤ Jw*τ^13 by positivity) e (hσ.trans (min_le_left ..)) (hsc.trans (min_le_left ..))
    x₀ hx₀ ν hT p hp hframe W hW _ (fun θ _ ↦ hvol θ) (bin.window frame K τ ρ Δ)
    (bin.measurableSet_window ..) (Hcost bin frame hτ hρ hΔ.le hb)
  let scale := 2*δ^2*α^2*r^4*ℓ^4*τ
  have hs : 0 ≤ scale := by dsimp only [scale]; positivity
  refine ⟨fun z ↦ ENNReal.ofReal scale * g z,measurable_const.mul hg,?_,?_⟩
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbnd := mul_le_mul_of_nonneg_left hint (show 0 ≤ ENNReal.ofReal scale from bot_le)
    rw [mul_left_comm _ (ν T)] at hbnd
    exact hbnd.trans_eq (congrArg (fun z ↦ ν T*z)
      (elliptic_physical_cost h hδ ho.le hf hJw.le hP₀ hT₀ hr hl hα hj hℓ))
  · intro θ hθ U hpU hZ' F P a ha S hPr hla hal hF hratio hflag f q hlead hq
      R' V' y N hR' hV' hN hy hfail z hz F₀ hrow hslope hbad hheight
    have hratio' : (r/a)/(sqrt (α^2)*j^3) ≤ ηf := by
      rw [hαr]
      exact hratio.trans (min_le_right ..)
    have hw := Hwin θ U hpU hZ' S hPr hla hal (hal.trans hl₁) hF hratio' hflag hlead hq
      hR' hV' hN hy hfail
    have hentry := Hg θ hθ U hpU hZ' S hPr hla hal hw z hz hrow hslope hbad
    exact (ENNReal.ofReal_le_ofReal hheight).trans
      ((ENNReal.ofReal_mul hs).le.trans (mul_le_mul_of_nonneg_left hentry bot_le))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
