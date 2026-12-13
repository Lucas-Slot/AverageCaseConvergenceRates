import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryJetVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedParameterSection

/-! A true jet box can be tested using separately chosen stationary
graphs for individual forms. Uniform hard bounds give one analytic graph
near their convex hull and identify every tested jet by uniqueness. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem coefficientObjective_scale {X : Type*} {m k : ℕ} (a : ℂ)
    (f : X × (Fin k → ℂ) → ℂ) (q : Fin m → X × (Fin k → ℂ) → ℂ) :
    coefficientObjective (fun v ↦ a*f v) (fun i v ↦ a*q i v) = fun v ↦ a*coefficientObjective f q v := by
  ext1 u
  simp only [coefficientObjective,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fiberGradient_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    (a : ℂ) {f : E × (Fin k → ℂ) → ℂ} {u : E × (Fin k → ℂ)} (hf : DifferentiableAt ℂ f u) :
    fiberGradient (fun v ↦ a*f v) u = a • fiberGradient f u := by
  rw [fiberGradient,(hf.hasFDerivAt.const_mul a).fderiv,map_smul]
  rfl

theorem protected_stationary_jet_volume {P : ℝ} (hP : 0 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P →
      ∀ {k : ℕ} (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (q : Fin 12 → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (s E : Set (Fin 12 → ℝ)), Convex ℝ s → E ⊆ s →
        ∀ {R : ℝ}, 0 < R → ∀ {α : ℂ}, α ≠ 0 →
        let D := ball (0 : Fin 2 → ℂ) (P+5)
        let F := coefficientObjective f q
        let N := coefficientObjective (fun v ↦ α*f v) (fun j v ↦ α*q j v)
        (∀ p ∈ s, ∀ z ∈ D, ‖fiberGradient N ((realSlice p,z),0)‖ < R/2 ∧
          ∀ w ∈ closedBall 0 R, AnalyticAt ℂ F ((realSlice p,z),w) ∧
            ‖fiberHessian N ((realSlice p,z),w)-diagonalHessian k 2‖ < 1 ∧
            ∀ j, AnalyticAt ℂ (q j) (z,w) ∧ (‖w‖ ≤ ‖fiberGradient N ((realSlice p,z),0)‖ →
              ‖q j (z,w)-binaryComplexMonomial j z‖ ≤ ε)) →
        ∀ (T : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin k → ℂ)),
        (∀ p ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖T p z‖ ≤ R ∧ fiberGradient N ((realSlice p,z),T p z) = 0) →
        let A (p : Fin 12 → ℝ) (i : Fin 12) :=
          (binaryComplexRow i (fun z ↦ F ((realSlice p,z),T p z)) (realSlice x)).re
        ∀ W : Set (Fin 12 → ℝ), MapsTo A E W → volume E ≤ 2*volume W := by
  obtain ⟨ε,hε,hvol⟩ := stationary_jet_volume hP
  refine ⟨ε,hε,?_⟩
  intro x hx k f q s E hs hEs R hR α hα D F N H T hT A W hbox
  let S := (realSlice '' s) ×ˢ D
  have hN : N = fun v ↦ α*F v := coefficientObjective_scale α f q
  have H' (u) (hu : u ∈ S) : ‖fiberGradient N (u,0)‖ < R/2 ∧
      ∀ w ∈ closedBall 0 R, AnalyticAt ℂ N (u,w) ∧ ‖fiberHessian N (u,w)-diagonalHessian k 2‖ < 1 := by
    rcases u with ⟨a,z⟩
    obtain ⟨⟨p,hp,rfl⟩,hz⟩ := hu
    refine ⟨(H p hp z hz).1,fun w hw' ↦ ⟨?_,((H p hp z hz).2 w hw').2.1⟩⟩
    rw [hN]
    exact analyticAt_const.mul ((H p hp z hz).2 w hw').1
  obtain ⟨U,G,_,hSU,hG⟩ := protected_parameter_section S hR N (fun u hu w h ↦ ((H' u hu).2 w h).1)
    (fun u hu ↦ (H' u hu).1) (fun u hu w h ↦ ((H' u hu).2 w h).2)
  have hzU (p) (hp : p ∈ s) (z) (hz : z ∈ D) : (realSlice p,z) ∈ U :=
    hSU ⟨mem_image_of_mem _ hp,hz⟩
  have hxD : realSlice x ∈ D := mem_ball_zero_iff.mpr (by linarith [(norm_realSlice_le x).trans hx])
  have hDnh : D ∈ 𝓝 (realSlice x) := isOpen_ball.mem_nhds hxD
  refine hvol x hx f q G s E hs hEs ?_ W ?_
  · intro p hp
    have Hx := hG _ (hzU p hp _ hxD)
    have hfa (z) (hz : z ∈ D) := ((H p hp z hz).2 (G (realSlice p,z))
      (mem_closedBall_zero_iff.mpr ((hG _ (hzU p hp z hz)).2.2.1.trans (by linarith)))).1
    have hstat (z) (hz : z ∈ D) : fiberGradient F ((realSlice p,z),G (realSlice p,z)) = 0 := by
      have hh := (hG _ (hzU p hp z hz)).2.2.2.1
      rw [hN,fiberGradient_scale α (hfa z hz).differentiableAt,smul_eq_zero] at hh
      exact hh.resolve_left hα
    refine ⟨hfa _ hxD,Hx.1,mem_of_superset hDnh hstat,?_⟩
    intro j
    have Hq (z) (hz : z ∈ D) := ((H p hp z hz).2 (G (realSlice p,z))
      (mem_closedBall_zero_iff.mpr ((hG _ (hzU p hp z hz)).2.2.1.trans (by linarith)))).2.2 j
    refine ⟨fun z hz ↦ (Hq z hz).1.comp (f := fun z ↦ (z,G (realSlice p,z)))
      (analyticAt_id.prod ((hG _ (hzU p hp z hz)).1.comp (f := fun z ↦ (realSlice p,z))
        (analyticAt_const.prod analyticAt_id))),fun z hz ↦ (Hq z hz).2 (hG _ (hzU p hp z hz)).2.1⟩
  · intro p hp
    have he : (fun z ↦ F ((realSlice p,z),G (realSlice p,z))) =ᶠ[𝓝 (realSlice x)]
        fun z ↦ F ((realSlice p,z),T p z) := by
      filter_upwards [hDnh,hT p hp] with z hz ht
      rw [(hG _ (hzU p (hEs hp) z hz)).2.2.2.2.1 _ (mem_closedBall_zero_iff.mpr ht.1) ht.2]
    have eq : stationaryBinaryJets f q G x p = A p := by
      ext1 i
      let l := binaryJetAxes i
      exact congrArg (fun L : ContinuousMultilinearMap ℂ (fun _ : Fin l.length ↦ Fin 2 → ℂ) ℂ ↦
        (L (fun j ↦ realSlice (Pi.single (l.get j) (1 : ℝ))) / (binaryJetFactorial i : ℂ)).re)
        ((he.iteratedFDeriv (𝕜 := ℂ) l.length).eq_of_nhds)
    rw [eq]
    exact hbox hp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
