import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.JointRealWindowMajorant
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingPhysicalSignedHeightMean

/-! The selected-disk majorant on a moving frame at a fixed horizontal grid point.
The density, height, and observed Taylor coefficients all use the same restart length. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

attribute [local irreducible] affineSignedObservation sampledPhysicalObservationSet
  affineRationalDenominator rationalDenominator
  RealWellMeasuredWindow.denominatorHeightAtScale RealWellMeasuredWindow.affineMajorantAtScale

private theorem SelectedRealWindowDisk.mono_on {S : Set (Fin 2 → ℝ)} {ε : ℕ → ℝ}
    {f g : ℕ → (Fin 2 → ℝ) → ℝ≥0∞} {z : ℝ≥0∞} (hf : SelectedRealWindowDisk S ε f z)
    (hfg : ∀ n y, y ∈ S → f n y ≤ g n y) : SelectedRealWindowDisk S ε g z := by
  filter_upwards [hf] with n hn
  obtain ⟨p,hp⟩ := hn
  refine ⟨p,fun y hy ↦ ?_⟩
  obtain ⟨hyS,hz⟩ := hp y hy
  exact ⟨hyS,hz.trans (hfg n y hyS)⟩

set_option maxHeartbeats 600000 in
theorem sampled_restarted_real_window_mean (h d : ℕ) (hd : 4 ≤ 2*d) {δ c R t H J M X : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {l r j α ℓ θ : ℝ}, 0 < l → 2*l ≤ 1 → 0 < r → r ≤ 1/2 → (hj : 0 < j) →
      0 < α → 0 < ℓ → 0 < θ → θ ≤ 1 → ∀ e : ℝ, r/l ≤ η →
      r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ},
      MeasurableSet T → ∀ A : Θ → AffineParameters (3+h), Measurable A →
      (∀ i ∈ T, ∃ U : ChartFrame (3+h), A i = (frameParameters (A i).1 U).1 ∧
        ‖frameParameters (A i).1 U‖ ≤ Z) →
      ∀ (two : Bool) (W : RealWellMeasuredWindow) (x : Fin 2 → ℝ),
      W.positive → W.guardAtScale ℓ r l α j θ → ‖x‖+ℓ*W.centerBound ≤ X →
      ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T*W.budgetAtScale (h := h) hd two ℓ D δ r l α j θ ∧
        ∀ i ∈ T, ∀ U : ChartFrame (3+h), A i = (frameParameters (A i).1 U).1 →
          ‖frameParameters (A i).1 U‖ ≤ Z →
          ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
            (S : SampledPlanarResidual F (A i).1 U P a δ ha hδ c B R t H J M Q V),
          P.r = r → l ≤ a → a ≤ 2*l → ∀ z : ℝ≥0∞,
          let ε (n : ℕ) := 1/((n : ℝ)+1)
          SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
            (fun n y ↦ W.denominatorHeightAtScale hd two (rationalDenominator d (A i).1 U)
              ℓ δ r l α j e (ε n) y (S.signedWellObservation hd hj (α^2) e ℓ x y)) z →
          z ≤ g (F,i) := by
  obtain ⟨K,s,R₀,k,η,D,_,_,_,_,hη,hD,Hobs⟩ :=
    moving_physical_signed_height_mean h d hd (c := c) hδ hR ht hH hJ hM hX Z V
  refine ⟨η,D,hη,hD,?_⟩
  intro l r j α ℓ θ hl hl₁ hr hr₁ hj hα hℓ hθ hθ₁ e hσ hsc Θ _ ν _ T hT A hA hframe
    two W x hW hguard hspan
  let E := sampledPhysicalObservationSet (d := d) T A δ r l
    (4*max 1 (Real.sqrt ((3/4 : ℝ)*c))⁻¹) K s M V
  let obs (v : (Form ((3+h)+1) (2*d) × Θ) × (Fin 2 → ℝ)) :=
    affineSignedObservation hd (v.1.1,A v.1.2) r δ j (α^2) e (δ*l*R₀) (δ^2*l^4*k^2/2) ℓ
      (x+ℓ • v.2)
  have hargs : Measurable (fun v : (Form ((3+h)+1) (2*d) × Θ) × (Fin 2 → ℝ) ↦
      ((v.1.1,A v.1.2),x+ℓ • v.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk (hA.comp (measurable_snd.comp measurable_fst))).prodMk
      (measurable_const.add (measurable_snd.const_smul ℓ))
  have hm := (measurable_affineSignedObservation hd r δ j (α^2) e (δ*l*R₀) (δ^2*l^4*k^2/2) ℓ).comp hargs
  change Measurable obs at hm
  obtain ⟨hE,hsource,hden⟩ := Hobs hl hl₁ hr hr₁ hj (sq_pos_of_pos hα) hℓ e hσ hsc ν hT A hA hframe
  have inside {y : Fin 2 → ℝ} (hy : y ∈ closedBall 0 W.centerBound) : ‖x+ℓ • y‖ ≤ X := by
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hℓ.le]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hℓ.le) _).trans hspan
  let ε (n : ℕ) := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  obtain ⟨hg,hall,hbudget⟩ := W.affineMajorantAtScale_mean hd two hA e hℓ hδ hr hl hα hj hθ hθ₁
    hD.le hW hguard (law _ _) ν T (E := E) hE hm ε hε (fun y hy ↦ hden x y (inside hy))
  refine ⟨_,hg,hbudget,?_⟩
  intro i hi U hAi hU F P a B Q ha S hPr hla hal z ε' hdisc
  obtain ⟨hFE,hsample⟩ := hsource i hi U hAi hU S hPr hla hal
  apply hall (F,i) hFE z
  apply SelectedRealWindowDisk.mono_on hdisc
  intro n y hy
  have hdenom : affineRationalDenominator d (A i) = rationalDenominator d (A i).1 U :=
    (congrArg (affineRationalDenominator d) hAi).trans (affineRationalDenominator_frame d (A i).1 U)
  have hid : obs ((F,i),y) = S.signedWellObservation hd hj (α^2) e ℓ x y :=
    hsample x y (inside hy)
  exact (congrArg₂ (fun D z' ↦ W.denominatorHeightAtScale hd two D ℓ δ r l α j e (ε n) y z')
    hdenom hid).symm.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
