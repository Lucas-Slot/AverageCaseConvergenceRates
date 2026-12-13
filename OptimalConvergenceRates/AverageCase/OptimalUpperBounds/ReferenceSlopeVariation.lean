import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FrozenStationaryJets

/-! Exact slope variation in a reference chart off its hard stationary graph.
Neither of the compared coefficient vectors needs its own stopping witness. -/

noncomputable section
open scoped Topology
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_slopes_mem_hardPlaneKernel {h d : ℕ} (hd : 1 ≤ 2*d) (p : Fin (3+h) → ℝ)
    (U : ChartFrame (3+h)) (G H : Form ((3+h)+1) (2*d)) :
    let j := softFlagEmbedding h
    let L (F : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl p U F)
    (L G).2 = (L H).2 → G-H ∈ hardPlaneKernel p U := by
  intro j L he
  have hh := frozen_slopes_variation hd p U j G H he
  have hsub : G-H = ∑ i : Fin 2, ((L G).1 i-(L H).1 i) • tiltObjective hd p U (j i) := by
    conv_lhs => rw [hh]
    abel
  rw [hsub]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  intro w hw
  change exactTiltCoordinate hd p U (j i) w = 0
  rw [exactTiltCoordinate_physical,hw i,zero_mul]

theorem reference_slope_variation (h d : ℕ) (hd : 1 ≤ d) {c δ R L : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ∀ G H' : Form ((3+h)+1) (2*d),
      let j := softFlagEmbedding h
      let Z (u : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv (by omega : 1 ≤ 2*d) j)
        (projectiveTaylorBlock le_rfl p U u)
      (Z G).2 = (Z H').2 →
      (∀ K, AnalyticOnNhd ℂ (S.exactProjectiveValue K) (ball 0 r)) ∧
      ∃ A : (Fin 2 → ℂ) →L[ℂ] ℂ, ∀ v ∈ ball 0 r,
        S.exactProjectiveValue G v = S.exactProjectiveValue H' v+A v.1 := by
  obtain ⟨r₀,C,hr₀,hC,H⟩ := physical_slot_unit (c := c) (L := L) h d 0 hd (Nat.zero_le _) hδ hR
  let r := min r₀ R
  have hr : 0 < r := lt_min hr₀ hR
  refine ⟨r,hr,?_⟩
  intro p U hp a ha ha₁ F P B t H₀ J M Q V S G H' j Z he
  let A : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ∑ i, ((δ*a*((Z G).1 i-(Z H').1 i) : ℝ) : ℂ) • ContinuousLinearMap.proj i
  have hh (v) (hv : v ∈ ball 0 r) (G) : AnalyticAt ℂ (S.exactProjectiveValue G) v :=
    (H hp ha ha₁ S v ((mem_ball_zero_iff.mp hv).le.trans (min_le_left ..))).1 G
  refine ⟨fun K v hv ↦ hh v hv K,A,eqOn_product_of_real hr (fun v hv ↦ hh v hv G)
    (fun v hv ↦ (hh v hv H').add ((A.analyticAt _).comp analyticAt_fst)) ?_⟩
  intro x w hx hw
  let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)
  let W := packFlagReal x w
  have hW : realSlice W ∈ ball 0 R := mem_ball_zero_iff.mpr ((packFlagReal_norm x w).trans_lt
    ((max_lt hx hw).trans_le (min_le_right ..)))
  obtain ⟨_,hinv,hreal,_⟩ := S.inverse (realSlice W) hW
  let y (i) := (S.I (realSlice W) i).re
  have hy : S.I (realSlice W) = realSlice y := funext fun i ↦
    Complex.ext rfl (by simpa only [realSlice,Complex.ofReal_im] using hreal (fun _ ↦ rfl) i)
  rw [hy] at hinv
  have hval (K : Form ((3+h)+1) (2*d)) : S.exactProjectiveValue K (realSlice x,realSlice w) =
      (affineProjectiveValue K (p+U (E y)) : ℂ) := by
    change projectiveValue K (realSlice p+complexFrame (E.trans U) (S.I (packFlagProduct h (realSlice x,realSlice w)))) = _
    rw [packFlagProduct_real]
    change projectiveValue K (realSlice p+complexFrame (E.trans U) (S.I (realSlice W))) = _
    rw [hy,complexFrame_real]
    have eq : realSlice p+realSlice ((E.trans U) y) = realSlice (p+U (E y)) := by ext i; simp [realSlice]
    rw [eq]
    exact projectiveValue_ofReal K _
  have hxy := frozen_tilt_values (by omega : 1 ≤ 2*d) p U E j (univ.map j)
    (fun i ↦ mem_map.mpr ⟨i,mem_univ _,rfl⟩) (δ*a) (coordinateBlockFrame_soft ha.ne' hδ.ne' S.N) G H' y W hinv he
  have hj (i : Fin 2) : W (j i) = x i := by simp [W,packFlagReal,j,softFlagEmbedding,reindexFlag]
  simp only [hj] at hxy
  rw [hval,hval,hxy]
  simp [A,realSlice,mul_assoc]
  ring

theorem hard_jets_of_soft_affine {k : ℕ} {f g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ}
    {z : Fin 2 → ℂ} {w : Fin k → ℂ} (A : (Fin 2 → ℂ) →L[ℂ] ℂ)
    (hf : AnalyticAt ℂ f (z,w)) (hg : AnalyticAt ℂ g (z,w))
    (he : f =ᶠ[𝓝 (z,w)] fun v ↦ g v+A v.1) :
    fiberGradient f (z,w) = fiberGradient g (z,w) ∧ fiberHessian f (z,w) = fiberHessian g (z,w) := by
  let c := A z
  have H := hard_jets_of_slice_eq hf (hg.add (analyticAt_const (v := c)))
    (he.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto w))
  have hd : fderiv ℂ (g+fun _ ↦ c) = fderiv ℂ g := funext fun _ ↦ fderiv_add_const _
  simpa only [fiberGradient,fiberHessian,hd] using H

theorem reference_target_slope_variation (h d : ℕ) (hd : 1 ≤ d) {c δ R L : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ∀ G H' : Form ((3+h)+1) (2*d),
      let j := softFlagEmbedding h
      let Z (u : Form ((3+h)+1) (2*d)) := splitTiltJet (slopeIndexEquiv (by omega : 1 ≤ 2*d) j)
        (projectiveTaylorBlock le_rfl p U u)
      (Z G).2 = (Z H').2 → ∀ (T : ChartFrame 2) (m : ℝ),
      ∃ A : (Fin 2 → ℂ) →L[ℂ] ℂ, ∀ z w, ‖(complexFrame T z,w)‖ < r →
        S.targetValue T m G (z,w) = S.targetValue T m H' (z,w)+A z ∧
        fiberGradient (S.targetValue T m G) (z,w) = fiberGradient (S.targetValue T m H') (z,w) ∧
        fiberHessian (S.targetValue T m G) (z,w) = fiberHessian (S.targetValue T m H') (z,w) := by
  obtain ⟨r,hr,H⟩ := reference_slope_variation (c := c) (L := L) h d hd hδ hR
  refine ⟨r,hr,?_⟩
  intro p U hp a ha ha₁ F P B t H₀ J M Q V S G H' j Z he T m
  obtain ⟨han,A,hA⟩ := H hp ha ha₁ S G H' he
  let f := softFrameMap (1+h) T
  let A' := (m : ℂ) • A.comp (complexFrame T)
  have heq (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) (hv : f v ∈ ball 0 r) :
      S.targetValue T m G v = S.targetValue T m H' v+A' v.1 := by
    change (m : ℂ)*S.exactProjectiveValue G (f v) = (m : ℂ)*S.exactProjectiveValue H' (f v)+(m : ℂ)*A (f v).1
    rw [hA _ hv,mul_add]
  refine ⟨A',?_⟩
  intro z w hz
  have hw : f (z,w) ∈ ball 0 r := mem_ball_zero_iff.mpr hz
  have haK (K : Form ((3+h)+1) (2*d)) : AnalyticAt ℂ (S.targetValue T m K) (z,w) :=
    analyticAt_const.mul ((han K _ hw).comp (f := f) (f.analyticAt (z,w)))
  exact ⟨heq _ hw,hard_jets_of_soft_affine A' (haK G) (haK H')
    (Filter.mem_of_superset (f.continuous.continuousAt (isOpen_ball.mem_nhds hw)) (fun v hv ↦ heq v hv))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
