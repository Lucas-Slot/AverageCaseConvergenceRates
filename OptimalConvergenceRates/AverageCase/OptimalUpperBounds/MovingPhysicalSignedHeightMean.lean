import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AffineSignedObservation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSignedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingObservationDensity

/-! # The physical Gaussian height estimate with a moving sampling point and flag

Only the forward affine data are observed. Existence of a bounded invertible frame
is required separately at each sampled parameter in the flag domain. The test height
can depend measurably on the sampling parameter as well as all fourteen measured rows. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def sampledPhysicalObservationSet {Θ : Type*} {h d : ℕ} (T : Set Θ)
    (p : Θ → AffineParameters (3 + h)) (δ r l N K s M V : ℝ) :
    Set (Form ((3 + h) + 1) (2 * d) × Θ) :=
  {z | z.2 ∈ T ∧ (z.1, p z.2) ∈ physicalObservationMatrixDomain h d δ r l N K s M V}

theorem measurableSet_sampledPhysicalObservationSet {Θ : Type*} [MeasurableSpace Θ] {h d : ℕ}
    {T : Set Θ} (hT : MeasurableSet T) {p : Θ → AffineParameters (3 + h)} (hp : Measurable p)
    (δ r l N K s M V : ℝ) : MeasurableSet (sampledPhysicalObservationSet (d := d) T p δ r l N K s M V) :=
  (hT.preimage measurable_snd).inter ((measurableSet_physicalObservationMatrixDomain h d δ r l N K s M V).preimage
    (measurable_fst.prodMk (hp.comp measurable_snd)))

theorem sampledPhysicalObservationSet_fiber {Θ : Type*} {h d : ℕ} {T : Set Θ} {θ : Θ}
    (ht : θ ∈ T) (p : Θ → AffineParameters (3 + h)) (U : ChartFrame (3 + h))
    (hf : p θ = (frameParameters (p θ).1 U).1) {δ r l : ℝ} (hδ : δ ≠ 0) (hr : 0 ≤ r) (hl : 0 < l)
    (N K s M V : ℝ) :
    (fun F ↦ (F, θ)) ⁻¹' sampledPhysicalObservationSet (d := d) T p δ r l N K s M V =
      physicalObservationDomain (p θ).1 U hδ r l N K s M V := by
  ext F
  change (θ ∈ T ∧ (F, p θ) ∈ _) ↔ _
  rw [and_iff_right ht]
  conv_lhs => rw [hf]
  exact mem_physicalObservationMatrixDomain_iff F (p θ).1 U hδ hr hl N K s M V

theorem moving_physical_signed_height_mean (h d : ℕ) (hd : 4 ≤ 2 * d)
    {δ c R t H J M X : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ K s R₀ k η D : ℝ, 0 < K ∧ 0 < s ∧ 0 < R₀ ∧ 0 < k ∧ 0 < η ∧ 0 < D ∧
    ∀ {l r j A L : ℝ}, 0 < l → 2 * l ≤ 1 → (hr : 0 < r) → r ≤ 1 / 2 →
      (hj : 0 < j) → 0 < A → 0 < L → ∀ e : ℝ, r / l ≤ η →
      r / (l * j) * (1 + j + |e|) * (X + 5) ≤ η →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
      ∀ p : Θ → AffineParameters (3 + h), Measurable p →
      (∀ θ ∈ T, ∃ U : ChartFrame (3 + h), p θ = (frameParameters (p θ).1 U).1 ∧
        ‖frameParameters (p θ).1 U‖ ≤ Z) →
      let E := sampledPhysicalObservationSet (d := d) T p δ r l
        (4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) K s M V
      let obs (F : Form ((3 + h) + 1) (2 * d)) (θ : Θ) :=
        affineSignedObservation hd (F, p θ) r δ j A e (δ * l * R₀) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L
      MeasurableSet E ∧
      (∀ θ ∈ T, ∀ U : ChartFrame (3 + h), p θ = (frameParameters (p θ).1 U).1 →
        ‖frameParameters (p θ).1 U‖ ≤ Z →
        ∀ {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)} {a B Q : ℝ}
          {ha : 0 < a} (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
          P.r = r → l ≤ a → a ≤ 2 * l → (F, θ) ∈ E ∧ ∀ q y : Fin 2 → ℝ, ‖q + L • y‖ ≤ X →
          obs F θ (q + L • y) = S.signedWellObservation hd hj A e L q y) ∧
      ∀ q y : Fin 2 → ℝ, ‖q + L • y‖ ≤ X →
      ∀ w : Θ × SignedJointOutput h hd → ℝ≥0∞, Measurable w →
      (∫⁻ z in E, w (z.2, obs z.1 z.2 (q + L • y)) ∂(law ((3 + h) + 1) (2 * d)).prod ν) ≤
        signedJointDensity D δ r j A L * ∫⁻ v, w v ∂(ν.restrict T).prod volume := by
  obtain ⟨K, s, R₀, k, η, D, hK, hs, hR₀, hk, hη, hD, Hmean⟩ :=
    physical_signed_height_mean h d hd hδ hR ht hH hJ hM hX Z V
  refine ⟨K, s, R₀, k, η, D, hK, hs, hR₀, hk, hη, hD, ?_⟩
  intro l r j A L hl hl₁ hr hr₁ hj hA hL e hσ hscale Θ _ ν _ T hT p hp hframe E obs
  let N := 4 * max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹
  have hE := measurableSet_sampledPhysicalObservationSet (d := d) hT hp δ r l N K s M V
  have hcore := Hmean hl hl₁ hr hr₁ hj hA hL e hσ hscale
  have he {θ : Θ} {U : ChartFrame (3 + h)} (hθ : p θ = (frameParameters (p θ).1 U).1)
      (F : Form ((3 + h) + 1) (2 * d)) (x : Fin 2 → ℝ) :
      obs F θ x = rawSignedObservation hd (p θ).1 U F r δ j A e (δ * l * R₀)
        (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L x := by
    dsimp only [obs]
    conv_lhs => rw [hθ]
    exact affineSignedObservation_frame hd (p θ).1 U F r δ j A e _ _ L x
  refine ⟨hE, ?_, ?_⟩
  · intro θ hθ U hf hZ F P a B Q ha S hPr hla hal
    obtain ⟨_, hsrc, _⟩ := hcore (p θ).1 U hZ
    obtain ⟨hm, hh⟩ := hsrc S hPr hla hal
    have hpre := sampledPhysicalObservationSet_fiber (d := d) hθ p U hf hδ.ne' hr.le hl N K s M V
    refine ⟨(show F ∈ (fun F ↦ (F, θ)) ⁻¹' E from hpre.symm ▸ hm), ?_⟩
    exact fun q y hy ↦ (he hf F _).trans (hh q y hy)
  · intro q y hy w hw
    let x := q + L • y
    have hm := (measurable_affineSignedObservation hd r δ j A e (δ * l * R₀)
      (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L).comp
      ((measurable_fst.prodMk (hp.comp measurable_snd)).prodMk (measurable_const (a := x)))
    apply moving_observation_density (law ((3 + h) + 1) (2 * d)) ν volume hT hE (fun _ hz ↦ hz.1)
      (fun z ↦ obs z.1 z.2 x) hm (signed_joint_density_finite D δ r j A L) _ w hw
    intro θ hθ g hg
    obtain ⟨U, hf, hZ⟩ := hframe θ hθ
    obtain ⟨_, _, hh⟩ := hcore (p θ).1 U hZ
    rw [sampledPhysicalObservationSet_fiber (d := d) hθ p U hf hδ.ne' hr.le hl N K s M V]
    simpa only [he hf] using hh q y hy g hg

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
