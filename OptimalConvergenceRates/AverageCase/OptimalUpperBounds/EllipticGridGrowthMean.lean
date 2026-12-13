import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticGrowthWindow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenterGrid

/-! # Mean contribution on a square mesh of elliptic centers

Two powers of the mesh size in the measured Taylor window pay for both center
coordinates. The same sampled form supplies the exceptional slope and all nonlinear rows. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 650000 in
theorem moving_elliptic_grid_growth_mean (h d : ℕ) (hd : 4 ≤ 2*d) {δ c R t H J M X : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {l r j A ℓ Y b κ P₀ Δ w I : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < A → 0 < ℓ → 0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 →
      0 ≤ P₀ → 0 < Δ → Δ ≤ 1 → 0 ≤ I →
    ∀ e : ℝ, r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ x₀ : Fin 2 → ℝ, ‖x₀‖+ℓ*(P₀+Y) ≤ X →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∀ W : Set (Θ × (slopeJetRemainder hd (softFlagEmbedding h) → ℝ)), MeasurableSet W →
    ∀ C : ℝ, (∀ θ ∈ T, volume ((fun z ↦ (θ,z)) ⁻¹' W) ≤ ENNReal.ofReal C) →
    ∀ B₀ : Set (Fin 12 → ℝ), MeasurableSet B₀ →
      ENNReal.ofReal w * ENNReal.ofReal (Y*κ*b) * volume B₀ ≤ ENNReal.ofReal (Δ^2*I) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T *
        ((signedJointDensity D δ r j A ℓ * (ENNReal.ofReal C * ENNReal.ofReal (ℓ^10))) *
          ENNReal.ofReal (8*Real.pi*(2*P₀+1)^2*I)) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → (θ,(slopeNonlinearBlocks hd (p θ).1 U F).2) ∈ W →
        ∀ z ∈ ellipticCenterGrid P₀ Δ,
        let x := x₀+ℓ • ![z.1,z.2]
        let f := microProfile (realChartValue (S.signedProfile hr hj A e)) x ℓ
        (fun i ↦ binaryTaylorRow i f 0) ∈ B₀ →
        ‖WithLp.toLp 2 (slopeCoefficients f 0)‖ ≤ b →
        ¬HasQuadraticGrowth (fun y ↦ f (WithLp.ofLp y)) (tiltSamplingDisk Y) κ 0 →
          ENNReal.ofReal w ≤ g (F,θ) := by
  classical
  obtain ⟨η,D,hη,hD,Hpoint⟩ :=
    moving_fine_growth_window h d hd (c := c) hδ hR ht hH hJ hM hX Z V
  refine ⟨η,D,hη,hD,?_⟩
  intro l r j A ℓ Y b κ P₀ Δ w I hl hl₁ hr hr₁ hj hA hℓ hY hb hκ hκ₁ hP₀ hΔ hΔ₁ hI
    e hσ hsc x₀ hx₀ Θ _ ν _ T hT p hp hframe W hW C hvol B₀ hB₀ hcost
  let G := ellipticCenterGrid P₀ Δ
  let x (z : ↥G) := x₀+ℓ • (![z.val.1,z.val.2] : Fin 2 → ℝ)
  have hx (z : ↥G) : ‖x z‖ + ℓ*Y ≤ X := by
    have hz := ellipticCenterGrid_norm hP₀ z.property
    calc _ ≤ (‖x₀‖+ℓ*P₀) + ℓ*Y := by
              apply add_le_add _ le_rfl
              refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
              rw [norm_smul,Real.norm_eq_abs,abs_of_pos hℓ]
              exact mul_le_mul_of_nonneg_left hz hℓ.le
         _ = ‖x₀‖+ℓ*(P₀+Y) := by ring
         _ ≤ X := hx₀
  choose E hE hprob Hentry using fun z ↦ Hpoint hl hl₁ hr hr₁ hj hA hℓ hY hb hκ hκ₁ e
    hσ hsc (x z) (hx z) ν hT p hp hframe W hW C hvol B₀ hB₀
  let U₀ := ⋃ z, E z
  have hU₀ : MeasurableSet U₀ := MeasurableSet.iUnion hE
  let μ := (law ((3+h)+1) (2*d)).prod ν
  let dens := signedJointDensity D δ r j A ℓ
  let c₀ := ENNReal.ofReal C
  let L₀ := ENNReal.ofReal (ℓ^10)
  let cap := dens * ENNReal.ofReal (8*Real.pi*Y*κ*b) * (c₀*(L₀*volume B₀))
  have hmass : μ U₀ ≤ (G.card : ℝ≥0∞)*(ν T*cap) := by
    apply (measure_iUnion_le (μ := μ) E).trans
    rw [tsum_fintype]
    exact (sum_le_sum (fun z _ ↦ hprob z)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul])
  have hcard : (G.card : ℝ≥0∞)*ENNReal.ofReal (Δ^2*I) ≤ ENNReal.ofReal ((2*P₀+1)^2*I) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (ellipticCenterGrid_card hP₀ hΔ hΔ₁) hI)
  refine ⟨U₀.indicator (fun _ ↦ ENNReal.ofReal w),measurable_const.indicator hU₀,?_,?_⟩
  · rw [lintegral_indicator_const hU₀]
    calc _ ≤ ENNReal.ofReal w * ((G.card : ℝ≥0∞)*(ν T*cap)) := by gcongr
         _ = ν T*((dens*(c₀*L₀))*
              (ENNReal.ofReal (8*Real.pi)*((G.card : ℝ≥0∞)*
                (ENNReal.ofReal w*ENNReal.ofReal (Y*κ*b)*volume B₀)))) := by
              dsimp only [cap]
              rw [show 8*Real.pi*Y*κ*b=(8*Real.pi)*(Y*κ*b) by ring,ENNReal.ofReal_mul (by positivity)]
              ac_rfl
         _ ≤ ν T*((dens*(c₀*L₀))*(ENNReal.ofReal (8*Real.pi)*
              ENNReal.ofReal ((2*P₀+1)^2*I))) := by
              gcongr
              exact (mul_le_mul_of_nonneg_left hcost bot_le).trans hcard
         _ = _ := by rw [mul_assoc (8*Real.pi),ENNReal.ofReal_mul (show 0 ≤ 8*Real.pi by positivity)]
  · intro θ hθ U hpU hZ F P a B Q ha S hPr hla hal hwin z hz x' f hrow hslope hfail
    subst r
    have hmem : (F,θ) ∈ U₀ := mem_iUnion.mpr
      ⟨⟨z,hz⟩,Hentry ⟨z,hz⟩ θ hθ U hpU hZ S rfl hla hal hwin hrow hslope hfail⟩
    rw [indicator_of_mem hmem]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
