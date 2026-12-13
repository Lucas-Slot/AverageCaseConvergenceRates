import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexStrips

/-! Volume of translated Taylor tests with the quartic fixed before integrating
the candidate vertex. This allows both cubic axes to be selected by the quartic. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem centered_jet_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) =
      ∫⁻ q : Fin 5 → ℝ, ∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ,
        volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) := by
  let D := (fun w : (((Fin 2 → ℝ) × (Fin 5 → ℝ)) × (Fin 4 → ℝ)) × (Fin 3 → ℝ) ↦
    (w.1.1.1,w.2,w.1.2,w.1.1.2)) ⁻¹' E
  have hm : MeasurableSet D := hE.preimage (by fun_prop)
  have hc := (measurable_measure_prodMk_left (ν := volume) hm).lintegral_prod_right' (ν := volume)
  calc _ = ∫⁻ z : Fin 2 → ℝ, ∫⁻ q : Fin 5 → ℝ, ∫⁻ c : Fin 4 → ℝ,
              volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) := by
            apply lintegral_congr
            intro z
            exact true_block_volume (Prod.mk z ⁻¹' E) (measurable_prodMk_left hE)
       _ = _ := lintegral_lintegral_swap hc.aemeasurable

theorem centered_volume_of_sections (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (Q : Set (Fin 5 → ℝ)) (hQ : MeasurableSet Q) (K : ℝ≥0∞)
    (hquartic : ∀ z u c q, (z,u,c,q) ∈ E → q ∈ Q)
    (hsections : ∀ q ∈ Q, (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ,
      volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E)) ≤ K) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) ≤ K*volume Q := by
  rw [centered_jet_volume E hE]
  have h (q : Fin 5 → ℝ) : (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ,
      volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E)) ≤ Q.indicator (fun _ ↦ K) q := by
    by_cases hq : q ∈ Q
    · rw [indicator_of_mem hq]
      exact hsections q hq
    · rw [indicator_of_notMem hq]
      have hzero (z c) : (fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun u hu ↦ hq (hquartic z u c q hu))
      simp [hzero]
  exact (lintegral_mono h).trans_eq (by rw [lintegral_indicator hQ,setLIntegral_const])

theorem centered_one_well_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (Q : Set (Fin 5 → ℝ)) (hQ : MeasurableSet Q) {P δ a b : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (B : ℝ≥0∞)
    (hquartic : ∀ z u c q, (z,u,c,q) ∈ E → q ∈ Q)
    (hquad : ∀ q ∈ Q, ∀ z c, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) ≤ B)
    (hrows : ∀ q ∈ Q, ∃ x y : ℝ, x^2+y^2=1 ∧ ∀ z u c, (z,u,c,q) ∈ E →
      z ∈ vertexStrip P δ x y ∧
        (cubicHermiteMatrix x y (-y) x).mulVec c ∈ rectangularBox ![a,δ,b,b]) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) ≤
      B*ENNReal.ofReal (128*P*a*b^2*δ^2)*volume Q := by
  apply centered_volume_of_sections E hE Q hQ _ hquartic
  intro q hq
  obtain ⟨x,y,hdir,hc⟩ := hrows q hq
  exact one_well_vertex_window E q hdir hP hδ ha hb B (hquad q hq) hc

theorem two_well_vertex_window (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (q : Fin 5 → ℝ)
    {P δ s a b x y u v : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxy : x^2+y^2=1) (huv : u^2+v^2=1) (ht : s ≤ |x*v-y*u|) (B : ℝ≥0∞)
    (hcenter : ∀ z j c, (z,j,c,q) ∈ E → ‖z‖ ≤ P)
    (hquad : ∀ z c, volume ((fun j : Fin 3 → ℝ ↦ (z,j,c,q)) ⁻¹' E) ≤ B)
    (hc : ∀ z j c, (z,j,c,q) ∈ E → (cubicHermiteMatrix x y u v).mulVec c ∈ rectangularBox ![a,δ,b,δ]) :
    (∫⁻ z : Fin 2 → ℝ, ∫⁻ c : Fin 4 → ℝ, volume ((fun j : Fin 3 → ℝ ↦ (z,j,c,q)) ⁻¹' E)) ≤
      B*ENNReal.ofReal (16*a*b/s^4*δ^2)*ENNReal.ofReal ((2*P)^2) := by
  let D := Metric.closedBall (0 : Fin 2 → ℝ) P
  let K := B*ENNReal.ofReal (16*a*b/s^4*δ^2)
  have h (z : Fin 2 → ℝ) : (∫⁻ c : Fin 4 → ℝ, volume ((fun j : Fin 3 → ℝ ↦ (z,j,c,q)) ⁻¹' E)) ≤
      D.indicator (fun _ ↦ K) z := by
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact two_well_cubic_window (Prod.mk z ⁻¹' E) q x y u v hxy huv hs ht ha hb hδ B (hquad z) (hc z)
    · rw [indicator_of_notMem hz]
      have hem (c) : (fun j : Fin 3 → ℝ ↦ (z,j,c,q)) ⁻¹' E = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun j hj ↦ hz (by simpa [D,Metric.mem_closedBall] using hcenter z j c hj))
      simp [hem]
  apply (lintegral_mono h).trans_eq
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,setLIntegral_const,Real.volume_pi_closedBall _ hP]
  rfl


theorem centered_two_well_volume (E : Set ((Fin 2 → ℝ) × BinaryJetBlocks)) (hE : MeasurableSet E)
    (Q : Set (Fin 5 → ℝ)) (hQ : MeasurableSet Q) {P δ s a b : ℝ} (hP : 0 ≤ P) (hδ : 0 ≤ δ)
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (B : ℝ≥0∞)
    (hquartic : ∀ z u c q, (z,u,c,q) ∈ E → q ∈ Q)
    (hcenter : ∀ z u c q, (z,u,c,q) ∈ E → ‖z‖ ≤ P)
    (hquad : ∀ q ∈ Q, ∀ z c, volume ((fun u : Fin 3 → ℝ ↦ (z,u,c,q)) ⁻¹' E) ≤ B)
    (hrows : ∀ q ∈ Q, ∃ x y u v : ℝ, x^2+y^2=1 ∧ u^2+v^2=1 ∧ s ≤ |x*v-y*u| ∧
      ∀ z j c, (z,j,c,q) ∈ E → (cubicHermiteMatrix x y u v).mulVec c ∈ rectangularBox ![a,δ,b,δ]) :
    (∫⁻ z : Fin 2 → ℝ, volume ((fun u ↦ (z,binaryOutputEquiv u)) ⁻¹' E)) ≤
      B*ENNReal.ofReal (16*a*b/s^4*δ^2)*ENNReal.ofReal ((2*P)^2)*volume Q := by
  apply centered_volume_of_sections E hE Q hQ _ hquartic
  intro q hq
  obtain ⟨x,y,u,v,hxy,huv,ht,hc⟩ := hrows q hq
  exact two_well_vertex_window E q hP hδ hs ha hb hxy huv ht B
    (fun z j c ↦ hcenter z j c q) (hquad q hq) hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
