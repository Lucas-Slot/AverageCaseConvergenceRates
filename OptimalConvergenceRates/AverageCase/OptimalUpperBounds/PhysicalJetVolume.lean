import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalCoefficientFamily
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConvexFiberVolume

/-! The volume of a box of twelve stationary Taylor coefficients in a fixed
physical chart. Both the hard derivative tests and the output Taylor rows
are taken on the actual homogeneous forms. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hard_jets_of_slice_eq {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {k : ℕ}
    {f : E × (Fin k → ℂ) → ℂ} {g : E' × (Fin k → ℂ) → ℂ} {p : E} {p' : E'} {w : Fin k → ℂ}
    (hf : AnalyticAt ℂ f (p,w)) (hg : AnalyticAt ℂ g (p',w))
    (he : (fun y ↦ f (p,y)) =ᶠ[𝓝 w] fun y ↦ g (p',y)) :
    fiberGradient f (p,w) = fiberGradient g (p',w) ∧ fiberHessian f (p,w) = fiberHessian g (p',w) := by
  have H {n : ℕ} (v : Fin n → Fin k → ℂ) :
      iteratedFDeriv ℂ n f (p,w) (fun i ↦ (0,v i)) = iteratedFDeriv ℂ n g (p',w) (fun i ↦ (0,v i)) := by
    rw [←slice_spatial_tensor hf v,←slice_spatial_tensor hg v,(he.iteratedFDeriv (𝕜 := ℂ) n).eq_of_nhds]
  constructor
  · ext1 i
    simpa [fiberGradient,hardGradientEval,iteratedFDeriv_one_apply] using H (fun _ : Fin 1 ↦ Pi.single i (1:ℂ))
  · apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simpa [fiberHessian,iteratedFDeriv_two_apply] using H ![u,v]

theorem physical_jet_target_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hP : 0 ≤ P₀) {bMax : ℝ} (hbMax : 0 < bMax) :
    ∃ b τ : ℝ, 0 < b ∧ b ≤ bMax ∧ 0 < τ ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (T : ChartFrame 2) {m μ : ℝ}, m ≠ 0 → μ ≠ 0 →
        let D := ball (0 : Fin 2 → ℂ) (P₀+5)
        (∀ z ∈ D, ‖complexFrame T z‖ ≤ τ) →
        ∀ (G : Form ((3+h)+1) (2*d)) (E : Set (Fin 12 → ℝ)),
        let physical := physicalCoefficientForm hd p U T m (δ*a) G
        let N (u) := S.targetValue T μ (physical u)
        (∀ u ∈ E, ∀ z ∈ D, ‖fiberGradient (N u) (z,0)‖ < τ ∧
          ∀ w ∈ closedBall 0 b, ‖fiberHessian (N u) (z,w)-diagonalHessian (1+h) 2‖ < 1) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ K : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
        (∀ u ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖K u z‖ ≤ b ∧ fiberGradient (N u) (z,K u z) = 0) →
        let A (u : Fin 12 → ℝ) (i : Fin 12) := (binaryComplexRow i
          (fun z ↦ S.targetValue T m (physical u) (z,K u z)) (realSlice x)).re
        ∀ W : Set (Fin 12 → ℝ), MapsTo A E W → volume E ≤ 2*volume W := by
  obtain ⟨ε,hε,hvol⟩ := convex_fiber_jet_volume hP
  obtain ⟨b₀,C,hb₀,hC,H⟩ := physical_monomial_response (c := c) (L := L) h d hd hδ hR
  let b := min b₀ bMax
  have hb : 0 < b := lt_min hb₀ hbMax
  have hbb : b ≤ b₀ := min_le_left ..
  let W := (P₀+5)^4
  have hW : 0 < W := by dsimp [W]; positivity
  let τ := min (b/2) (ε/(W*C))
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτb : τ ≤ b/2 := min_le_left ..
  have hε' : τ*(W*C) ≤ ε := (le_div_iff₀ (mul_pos hW hC)).mp (min_le_right ..)
  refine ⟨b,τ,hb,min_le_right ..,hτ,?_⟩
  intro p U hp a ha ha₁ F P B t H₀ J M Q V S T m μ hm hμ D hT G E physical N hN x hx K hK A W hbox
  let α : ℂ := (μ:ℂ)/(m:ℂ)
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have hα : α ≠ 0 := div_ne_zero (by exact_mod_cast hμ) hm'
  let slots := normalizedPhysicalSlot hd p U T m (δ*a)
  let f := S.targetValue T m G
  let q (j : Fin 12) := S.targetValue T m (slots j)
  let scaled := coefficientObjective (fun v ↦ α*f v) (fun j v ↦ α*q j v)
  have hresp (z) (hz : z ∈ D) (y) (hy : y ∈ closedBall (0 : Fin (1+h) → ℂ) b) :=
    H hp ha ha₁ S T hm (z,y) ((show ‖(complexFrame T z,y)‖ ≤ b from
      max_le ((hT z hz).trans (by linarith)) (mem_closedBall_zero_iff.mp hy)).trans hbb)
  have hscale (u) (z) (y) : scaled ((realSlice u,z),y) = N u (z,y) := by
    change coefficientObjective _ _ _ = _
    rw [coefficientObjective_scale]
    change α * coefficientObjective (S.targetValue T m G) (fun j ↦ S.targetValue T m (slots j)) _ = _
    rw [physical_coefficient_family]
    change ((μ:ℂ)/(m:ℂ))*((m:ℂ)*_) = (μ:ℂ)*_
    field_simp <;> rfl
  have hjets (u) (z) (hz : z ∈ D) (y) (hy : y ∈ closedBall (0 : Fin (1+h) → ℂ) b) :=
    hard_jets_of_slice_eq (coefficientObjective_analytic (fun v ↦ α*f v) (fun j v ↦ α*q j v)
      (analyticAt_const.mul ((hresp z hz y hy).1 G)) (fun j ↦ analyticAt_const.mul ((hresp z hz y hy).1 (slots j))) (realSlice u))
      (show AnalyticAt ℂ (N u) (z,y) from
        ((H hp ha ha₁ S T hμ (z,y) ((max_le ((hT z hz).trans (by linarith)) (mem_closedBall_zero_iff.mp hy)).trans hbb)).1 (physical u)))
      (Filter.Eventually.of_forall (hscale u z))
  apply hvol x hx f q E hb hα (fun _ ↦ τ) _ _ K _ W
  · intro u hu
    change (fun i ↦ (binaryComplexRow i (fun z ↦ coefficientObjective f q ((realSlice u,z),K u z)) (realSlice x)).re) ∈ _
    have eq (z) := physical_coefficient_family S T m G u z (K u z) (hd := hd)
    simpa only [f,q,slots,eq] using hbox hu
  · intro z hz
    refine ⟨hτb,?_⟩
    intro y hy
    refine ⟨(hresp z hz y hy).1 G,?_⟩
    intro i
    refine ⟨(hresp z hz y hy).1 (slots i),?_⟩
    intro hy'
    have h₁ := binaryComplexMonomial_bound i (show 1 ≤ P₀+5 by linarith) z (mem_ball_zero_iff.mp hz).le
    have h₂ : ‖(complexFrame T z,y)‖ ≤ τ := max_le (hT z hz) hy'
    exact ((hresp z hz y hy).2 i).trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ hC.le)
      (by positivity) hW.le).trans (by linarith only [hε']))
  · intro u hu z hz
    refine ⟨(hjets u z hz 0 (mem_closedBall_self hb.le)).1 ▸ (hN u hu z hz).1,?_⟩
    intro y hy
    rw [(hjets u z hz y hy).2]
    exact (hN u hu z hz).2 y hy
  · intro u hu
    have hxD : realSlice x ∈ D := mem_ball_zero_iff.mpr (by linarith [(norm_realSlice_le x).trans hx])
    filter_upwards [isOpen_ball.mem_nhds hxD,hK u hu] with z hz ht
    exact ⟨ht.1,(hjets u z hz _ (mem_closedBall_zero_iff.mpr ht.1)).1.trans ht.2⟩

theorem physical_jet_box_volume (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R L P₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hP : 0 ≤ P₀) {bMax : ℝ} (hbMax : 0 < bMax) :
    ∃ b τ : ℝ, 0 < b ∧ b ≤ bMax ∧ 0 < τ ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
        {B t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (T : ChartFrame 2) {m μ : ℝ}, m ≠ 0 → μ ≠ 0 →
        let D := ball (0 : Fin 2 → ℂ) (P₀+5)
        (∀ z ∈ D, ‖complexFrame T z‖ ≤ τ) →
        ∀ (G : Form ((3+h)+1) (2*d)) (E : Set (Fin 12 → ℝ)),
        let physical := physicalCoefficientForm hd p U T m (δ*a) G
        let N (u) := S.targetValue T μ (physical u)
        (∀ u ∈ E, ∀ z ∈ D, ‖fiberGradient (N u) (z,0)‖ < τ ∧
          ∀ w ∈ closedBall 0 b, ‖fiberHessian (N u) (z,w)-diagonalHessian (1+h) 2‖ < 1) →
        ∀ (x : Fin 2 → ℝ), ‖x‖ ≤ P₀ → ∀ K : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin (1+h) → ℂ),
        (∀ u ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖K u z‖ ≤ b ∧ fiberGradient (N u) (z,K u z) = 0) →
        let A (u : Fin 12 → ℝ) (i : Fin 12) := (binaryComplexRow i
          (fun z ↦ S.targetValue T m (physical u) (z,K u z)) (realSlice x)).re
        ∀ w : Fin 12 → ℝ, (∀ i, 0 ≤ w i) → MapsTo A E (rectangularBox w) →
          volume E ≤ ENNReal.ofReal (2*∏ i, 2*w i) := by
  obtain ⟨b,τ,hb,hb',hτ,H⟩ := physical_jet_target_volume (c := c) (L := L) h d hd hδ hR hP hbMax
  refine ⟨b,τ,hb,hb',hτ,?_⟩
  intro p U hp a ha ha₁ F P B t H₀ J M Q V S T m μ hm hμ D hT G E physical N hN x hx K hK A w hw hbox
  exact (H hp ha ha₁ S T hm hμ hT G E hN x hx K hK _ hbox).trans_eq (twice_rectangularBox_volume w hw)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
