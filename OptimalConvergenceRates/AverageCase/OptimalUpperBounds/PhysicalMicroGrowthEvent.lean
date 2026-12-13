import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ObservedMicroGrowth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledMicroGrowthProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSignedHeightMean

/-! A common Borel event in the coefficients and the affine frame captures
bad growth of the sampled objective. Its probability in each fixed frame
admits the exceptional slope bound with any nonlinear observation window. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 600000 in
theorem physical_micro_growth_event (h d : ℕ) (hd : 4 ≤ 2*d) {δ c R t H J M X : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hX : 0 ≤ X) (Z V : ℝ) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
      ∀ {l r j A L Y b κ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < A → 0 < L → 0 ≤ Y → 0 ≤ b → 0 < κ → κ ≤ 1 → ∀ e : ℝ,
      r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η → ∀ x : Fin 2 → ℝ, ‖x‖+L*Y ≤ X →
      ∃ (E : Set (MovingParameters (3+h) d)) (obs : MovingParameters (3+h) d → SignedJointOutput h hd),
      MeasurableSet E ∧ Measurable obs ∧ ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)), ‖frameParameters p U‖ ≤ Z →
      let frame (F : Form ((3+h)+1) (2*d)) := (F,(frameParameters p U).1)
      (∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a B Q : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → let v := S.signedWellObservation hd hj A e L x 0
        obs (frame F) = v ∧ (‖WithLp.toLp 2 v.2‖ ≤ b →
        ¬HasQuadraticGrowth (fun y ↦ microProfile (realChartValue (S.signedProfile hr hj A e)) x L (WithLp.ofLp y))
          (tiltSamplingDisk Y) κ 0 → frame F ∈ E)) ∧
      ∀ W : Set ((slopeJetRemainder hd (softFlagEmbedding h) → ℝ) × (Fin 12 → ℝ)), MeasurableSet W →
      law ((3+h)+1) (2*d) (frame ⁻¹' E ∩ (fun F ↦ (obs (frame F)).1) ⁻¹' W) ≤
        signedJointDensity D δ r j A L * ENNReal.ofReal (8*Real.pi*Y*κ*b) * volume W := by
  obtain ⟨K,s,hK,hs,_,hsource⟩ := sampled_observation_domain h (c := c) (Z := Z) hδ ht
  obtain ⟨R',t',H',J',ε,hR',ht',hH',hJ',hε,hsection⟩ := physicalObservationDomain_sections h hK.le hs hM
  let R₀ := min R R'
  let k := min (R₀/16) (min (min t t'/2) (min H H'/4))
  have hR₀ : 0 < R₀ := lt_min hR hR'
  have ht₀ := lt_min ht ht'
  have hH₀ := lt_min hH hH'
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkR : 16*k ≤ R₀ := by linarith only [min_le_left (R₀/16) (min (min t t'/2) (min H H'/4))]
  have hkt : k < min t t' := ((min_le_right ..).trans (min_le_left ..)).trans_lt (half_lt_self ht₀)
  have hkH : k < min H H'/2 := ((min_le_right ..).trans (min_le_right ..)).trans_lt
    (by linarith only [hH₀] : min H H'/4 < min H H'/2)
  obtain ⟨ηs,hs₀,Hsrc⟩ := signed_micro_disk_observation h hR₀ hJ hk hkR
    (hkt.trans_le (min_le_left ..)) (hkH.trans_le (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)))
  obtain ⟨ηa,ha₀,Haux⟩ := signed_micro_disk_observation h hR₀ hJ' hk hkR
    (hkt.trans_le (min_le_right ..)) (hkH.trans_le (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)))
  obtain ⟨ηp,D,hηp,hD,Hprob⟩ := sampled_micro_growth_probability (c := c) (B := 1) (Q := 1)
    (V := V) h d hd hδ hR₀ ht' hH' hJ' hM hX Z
  let η := min (min ε ηs) (min ηa ηp)
  have hdomcut : η ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have hscut : η ≤ ηs := (min_le_left ..).trans (min_le_right ..)
  have hacut : η ≤ ηa := (min_le_right ..).trans (min_le_left ..)
  have hpcut : η ≤ ηp := (min_le_right ..).trans (min_le_right ..)
  refine ⟨η,D,lt_min (lt_min hε hs₀) (lt_min ha₀ hηp),hD,?_⟩
  intro l r j A L Y b κ hl hl₁ hr hr₁ hj hA hL hY hb hκ hκ₁ e hσ hscale x hx
  let N := 4*max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹
  let dom := physicalObservationMatrixDomain h d δ r l N K s M V
  let obs (u : MovingParameters (3+h) d) := affineSignedObservation hd u r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) L x
  have hargs : Measurable (fun u : MovingParameters (3+h) d ↦ (u,x)) := measurable_id.prodMk measurable_const
  have hm := (measurable_affineSignedObservation (h := h) hd r δ j A e (δ*l*R₀)
    (δ^2*l^4*k^2/2) L).comp hargs
  change Measurable obs at hm
  obtain ⟨bad,hbad,Hbad⟩ := affine_micro_growth_test h d r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) L Y κ x
  let E := dom ∩ ({u : MovingParameters (3+h) d | ‖WithLp.toLp 2 (obs u).2‖ ≤ b} ∩ bad)
  have hcLp : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → TiltPlane) := PiLp.continuous_toLp ..
  have hgrad : Measurable (fun u : MovingParameters (3+h) d ↦ ‖WithLp.toLp 2 (obs u).2‖) :=
    (hcLp.measurable.comp (measurable_snd.comp hm)).norm
  have hE : MeasurableSet E := (measurableSet_physicalObservationMatrixDomain h d δ r l N K s M V).inter
    ((measurableSet_le hgrad measurable_const).inter hbad)
  refine ⟨E,obs,hE,hm,?_⟩
  intro p U hp frame
  have hframe (F) : obs (frame F) =
      rawSignedObservation hd p U F r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) L x :=
    affineSignedObservation_frame hd p U F r δ j A e (δ*l*R₀) (δ^2*l^4*k^2/2) L x
  have hdom (F) : frame F ∈ dom ↔ F ∈ physicalObservationDomain p U hδ.ne' r l N K s M V :=
    mem_physicalObservationMatrixDomain_iff F p U hδ.ne' hr.le hl N K s M V
  constructor
  · intro F P a B Q ha S hPr hla hal v
    subst r
    obtain ⟨ho,hc,he⟩ := Hsrc hd (S.restrictInverseRadius (min_le_left R R')) hj hA hL hl hla hal hY e
      (hσ.trans hscut) (hscale.trans hscut) x hx
    have hh : obs (frame F) = v := (hframe F).trans ho
    refine ⟨hh,fun hg hfail ↦ ⟨(hdom F).mpr (hsource S (hal.trans hl₁) hp hla hal),?_,?_⟩⟩
    · change ‖WithLp.toLp 2 (obs (frame F)).2‖ ≤ b
      rwa [hh]
    · exact (Hbad p U F _ hc he).mpr hfail
  · intro W hW
    have hfr : Measurable frame := measurable_id.prodMk measurable_const
    have hevent : MeasurableSet (frame ⁻¹' E ∩ (fun F ↦ (obs (frame F)).1) ⁻¹' W) :=
      (hE.preimage hfr).inter (hW.preimage (measurable_fst.comp (hm.comp hfr)))
    apply Hprob hl hr hj hA hL hY hb hκ hκ₁ e (hσ.trans hpcut) (hscale.trans hpcut) p U hp x hx _ W hevent hW
    intro F hF
    obtain ⟨⟨hFd,hFg,hFb⟩,hFw⟩ := hF
    obtain ⟨a,ha,P,hla,hal,hPr,⟨S⟩⟩ := hsection (by omega) hr hr₁ hl hδ (B := 1) (Q := 1)
      zero_le_one p U F (hσ.trans hdomcut) ((hdom F).mp hFd)
    let S₀ := S.restrictInverseRadius (min_le_right R R')
    refine ⟨P,a,ha,S₀,hPr,hla,hal,hal.trans hl₁,?_⟩
    subst r
    obtain ⟨ho,hc,he⟩ := Haux hd S₀ hj hA hL hl hla hal hY e (hσ.trans hacut) (hscale.trans hacut) x hx
    have hh := (hframe F).trans ho
    change (obs (frame F)).1 ∈ W at hFw
    change ‖WithLp.toLp 2 (obs (frame F)).2‖ ≤ b at hFg
    rw [hh] at hFw hFg
    exact ⟨hFw,hFg,(Hbad p U F _ hc he).mp hFb⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
