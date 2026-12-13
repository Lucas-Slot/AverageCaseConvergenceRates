import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledJetTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampleDomainBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTensorBounds

/-! Gaussian incidence for a point and a nested two- and three-plane witness, with
no measurable selection of the point or frame. -/

noncomputable section

open Set Metric Finset MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def NestedFlagAt {h d : ℕ} (G : Form ((3+h)+1) (2*d)) (x : FlagAxis h → ℝ)
    (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)) (X L A r a : ℝ) : Prop :=
    ‖x‖ ≤ X ∧ |LinearMap.det W.symm.toLinearMap| = 1 ∧
    (∀ v, ‖W v‖ ≤ L*‖v‖) ∧ (∀ v, ‖W.symm v‖ ≤ L*‖v‖) ∧
    let f (z : Fin (3+h) → ℝ) := affineProjectiveValue G (reindexFlag h x + coordinateFlagFrame W z)
    let w := chartAxisWeight (h := h) r a
    (∀ i, |tensorComponent f (firstAxis i) 0| ≤ A*r^3) ∧
    (∀ i j, |tensorComponent f (secondAxes i j) 0| ≤ A*w i*w j) ∧
    (∀ i j k, |tensorComponent f (thirdAxes i j k) 0| ≤ A*(w i+w j+w k))

def nestedFlagWitness {h d : ℕ} (G : Form ((3+h)+1) (2*d)) (X L A r a : ℝ) : Prop :=
  ∃ (x : FlagAxis h → ℝ) (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)),
    NestedFlagAt G x W X L A r a

private theorem frame_unit_column {h : ℕ} (W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hW : ∀ v, ‖W v‖ ≤ L*‖v‖) (j : Fin (3+h)) :
    ‖coordinateFlagFrame W (Pi.single j 1)‖ ≤ L := by
  obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective j
  rw [← reindex_single,coordinateFlagFrame_reindex,norm_reindexFlag]
  apply (hW _).trans (mul_le_of_le_one_right hL _)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases hh : k=i <;> simp [Pi.single_apply,hh]

/-- Every sample in the translated box obeys the jet inequalities at the given flag. -/
theorem nested_flag_sampling_jets {h d : ℕ} (hd : 3 ≤ 2*d) {B X L A : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hL : 0 < L) (hA : 0 ≤ A) :
    ∃ Z D : ℝ, 0 ≤ Z ∧ 0 ≤ D ∧ ∀ {r a : ℝ}, 0 < r → r ≤ a → a ≤ 1 →
      ∀ {G : Form ((3+h)+1) (2*d)} {x : FlagAxis h → ℝ}
        {W : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ)}, ‖G‖ ≤ B →
        NestedFlagAt G x W X L A r a → ∀ {c : ℝ}, 0 ≤ c → c ≤ 1/2 →
        (Fintype.card (FlagAxis h) : ℝ)*c ≤ 1/4 → ∀ u ∈ flagSamplingBox h c r a,
        (G, fun j ↦ adaptedSampleBase x W j + W (u j)) ∈
          sampledFlagJetSet hd (physicalFlagDomain h Z) physicalFlagParameters (max Z (Z^2)) D r a := by
  let B' := max B (X+4*L+1)
  have hB' : 0 ≤ B' := hB.trans (le_max_left ..)
  obtain ⟨T,hTpos,hTbound⟩ := chart_tensor_bound_scaled (3+h) d 4 B' hL
  obtain ⟨D,hD,htransport⟩ := weighted_tensor_sampling (n := 3+h) hA hTpos.le
  refine ⟨B',3*D,hB',by positivity,?_⟩
  intro r a hr hra ha G x W hG hflag c hc hc' hcN u hu
  obtain ⟨hx,_,hW,hWi,hg,hH,hT⟩ := hflag
  have ha₀ := hr.trans_le hra
  let x₀ := reindexFlag h x
  let W₀ := coordinateFlagFrame W
  let f (z : Fin (3+h) → ℝ) := affineProjectiveValue G (x₀ + W₀ z)
  have hf : ContDiff ℝ ⊤ f := (contDiff_affineProjectiveValue G).comp
    (contDiff_const.add W₀.toContinuousLinearEquiv.contDiff)
  let s (j : Option (FlagAxis h)) := adaptedSampleBase x W j + W (u j)
  let δ := u none
  let v := reindexFlag h δ
  obtain ⟨hδ,K,hcol,hK,hKi,hKw₁,hKw₂⟩ := sample_box_properties x W hc hc' hcN hr.le hra ha₀ ha hu
  have hδr : ‖δ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ (hδ i).1
  let K₀ := coordinateFlagFrame K
  have hdom := sampled_frame_domain hX hL.le x δ hx (hδr.trans (hra.trans ha)) W K hW hWi hK hKi s rfl hcol
  have hdom' : s ∈ physicalFlagDomain h B' := by
    refine ⟨(closedBall_subset_closedBall (le_max_right ..)) hdom.1,?_⟩
    exact ⟨hdom.2.1.trans (le_max_right ..),fun z ↦ (hdom.2.2 z).trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (norm_nonneg _))⟩
  have hpar := sample_frame_parameters x δ W K s rfl hcol
  have hloc : reindexFlag h (x+W δ) = x₀+W₀ v := by simp [x₀,W₀,v]
  have hwt (i : Fin (3+h)) : chartAxisWeight r a i = axisWeight r a ((flagAxisEquiv h).symm i) := by
    simpa using flagAxis_weight_reindex r a ((flagAxisEquiv h).symm i)
  have hcoeff (i j : Fin (3+h)) : K₀ (Pi.single j 1) i =
      K (Pi.single ((flagAxisEquiv h).symm j) 1) ((flagAxisEquiv h).symm i) := by
    obtain ⟨k,rfl⟩ := (flagAxisEquiv h).surjective j
    rw [← reindex_single,Equiv.symm_apply_apply]
    exact congrFun (coordinateFlagFrame_reindex K _) i
  have H' := htransport f hf r (chartAxisWeight r a) v (fun i j ↦ K₀ (Pi.single j 1) i) hr.le
    (fun i ↦ (hwt i).symm ▸ (flag_translation_widths hr.le hra ha₀ ha _).1)
    (fun i ↦ (hδ _).1) (fun i ↦ (hwt i).symm ▸ (hδ _).2)
    (fun i j ↦ (hcoeff i j).symm ▸ hKw₁ _ _)
    (fun i j ↦ by rw [hwt,hwt,hcoeff]; exact hKw₂ _ _) hg hH hT
  have hfourth (t : ℝ) (ht : t ∈ Set.Icc 0 1) (i : Fin 4 → Fin (3+h)) :
      |tensorComponent f i (t • v)| ≤ T := by
    rw [tensorComponent,affine_tensor_apply (contDiff_affineProjectiveValue G)]
    have hpoint : ‖x₀ + W₀ (t • v)‖ ≤ B' := by
      have hh : W₀ (t • v) = reindexFlag h (W (t • δ)) := by
        change coordinateFlagFrame W (t • reindexFlag h δ) = _
        rw [← map_smul,coordinateFlagFrame_reindex]
      rw [hh]
      apply (norm_add_le ..).trans
      rw [show ‖x₀‖ = ‖x‖ from norm_reindexFlag _,norm_reindexFlag]
      have hv : ‖t • δ‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg ht.1];
                                   exact mul_le_one₀ ht.2 (norm_nonneg _) (hδr.trans (hra.trans ha))
      apply le_trans _ (le_max_right ..)
      linarith [(hW _).trans (mul_le_of_le_one_right hL.le hv)]
    exact hTbound G _ (hG.trans (le_max_left ..)) hpoint _ (fun j ↦ frame_unit_column W hL.le hW _)
  obtain ⟨b₁,b₂,b₃⟩ := H' hfourth
  refine ⟨hdom',hG.trans ((le_max_left B _).trans (le_max_left ..)),?_⟩
  intro j
  change |movingTaylorBlock (G,physicalFlagParameters s) _| ≤ _
  rw [hpar, movingTaylorBlock_eq hd,hloc]
  exact sampled_jet_of_tensors hd G x₀ v W₀ K₀ hr.le hra hD b₁ b₂ b₃ j

/-- At fixed coefficient and chart cutoffs, a moving nested witness costs
`r^14 a^14` even with no hard axes. Existence is quantified over every center
and all volume-preserving bases with the given uniform conditioning. -/
theorem nested_flag_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {B X L A : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hL : 0 < L) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ r a : ℝ, 0 < r → r ≤ a → a ≤ 1 →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ B ∧ nestedFlagWitness G X L A r a} ≤
        ENNReal.ofReal (C*r^14*a^14) := by
  let N : ℝ := Fintype.card (FlagAxis h)
  let c := 1/(4*(N+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hc : 0 < c := by dsimp [c]; positivity
  have hcN : N*c ≤ 1/4 := by dsimp [c]; field_simp; linarith
  have hc' : c ≤ 1/2 := by dsimp [c]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  obtain ⟨Z,D,hZ,hD,Hjets⟩ := nested_flag_sampling_jets (h := h) hd hB hX hL hA
  obtain ⟨C,hC,H⟩ := physical_flag_box_incidence (h := h) hd hZ hD hc
  refine ⟨C,hC,?_⟩
  intro r a hr hra ha
  apply (measure_mono ?_).trans (H r a hr (hr.trans_le hra))
  rintro G ⟨hG,x,W,hflag⟩
  exact ⟨W,adaptedSampleBase x W,hflag.2.1,Hjets hr hra ha hG hflag hc.le hc' hcN⟩

/-- The probability budget at a stop with three soft directions. -/
theorem three_direction_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {B X L A : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hL : 0 < L) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ B ∧ nestedFlagWitness G X L A r r} ≤
        ENNReal.ofReal (C*r^28) := by
  obtain ⟨C,hC,H⟩ := nested_flag_incidence (h := h) hd hB hX hL hA
  refine ⟨C,hC,fun r hr hr' ↦ ?_⟩
  convert H r r hr le_rfl hr' using 2 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
