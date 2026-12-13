import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConvexHardJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProtectedJetVolume

/-! Volume on an arbitrary tested coefficient fiber. The hard derivative
bounds are tested only on its elements. They extend to its convex hull;
the input width and error tests on the physical impulses are unchanged. -/

noncomputable section
open Set Metric Complex Filter Finset MeasureTheory
open scoped Topology ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem convex_fiber_jet_volume {P : ℝ} (hP : 0 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P →
      ∀ {k : ℕ} (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (q : Fin 12 → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
        (E : Set (Fin 12 → ℝ)) {R : ℝ}, 0 < R → ∀ {α : ℂ}, α ≠ 0 →
        let D := ball (0 : Fin 2 → ℂ) (P+5)
        let F := coefficientObjective f q
        let N := coefficientObjective (fun v ↦ α*f v) (fun j v ↦ α*q j v)
        ∀ r : (Fin 2 → ℂ) → ℝ,
        (∀ z ∈ D, r z ≤ R/2 ∧ ∀ w ∈ closedBall 0 R, AnalyticAt ℂ f (z,w) ∧
          ∀ j, AnalyticAt ℂ (q j) (z,w) ∧ (‖w‖ ≤ r z → ‖q j (z,w)-binaryComplexMonomial j z‖ ≤ ε)) →
        (∀ p ∈ E, ∀ z ∈ D, ‖fiberGradient N ((realSlice p,z),0)‖ < r z ∧ ∀ w ∈ closedBall 0 R,
          ‖fiberHessian N ((realSlice p,z),w)-diagonalHessian k 2‖ < 1) →
        ∀ (T : (Fin 12 → ℝ) → (Fin 2 → ℂ) → (Fin k → ℂ)),
        (∀ p ∈ E, ∀ᶠ z in 𝓝 (realSlice x), ‖T p z‖ ≤ R ∧ fiberGradient N ((realSlice p,z),T p z) = 0) →
        let A (p : Fin 12 → ℝ) (i : Fin 12) := (binaryComplexRow i (fun z ↦ F ((realSlice p,z),T p z)) (realSlice x)).re
        ∀ W : Set (Fin 12 → ℝ), MapsTo A E W → volume E ≤ 2*volume W := by
  obtain ⟨ε,hε,H⟩ := protected_stationary_jet_volume hP
  refine ⟨ε,hε,?_⟩
  intro x hx k f q E R hR α hα D F N r hq he T hT A W hbox
  apply H x hx f q (convexHull ℝ E) E (convex_convexHull ℝ E) (subset_convexHull ℝ E) hR hα _ T hT W hbox
  intro p hp z hz
  have H₀ := (hq z hz).2 0 (mem_closedBall_self hR.le)
  let f' (v) := α*f v
  let q' (i v) := α*q i v
  have hc := convex_hard_gradient_window f' q' (analyticAt_const.mul H₀.1)
    (fun j ↦ analyticAt_const.mul (H₀.2 j).1) (r z)
  have hg := convexHull_min (t := {a | ‖fiberGradient N ((realSlice a,z),0)‖ < r z})
    (fun a ha ↦ (he a ha z hz).1) hc hp
  refine ⟨lt_of_lt_of_le hg (hq z hz).1,?_⟩
  intro y hy
  have H' := (hq z hz).2 y hy
  have hqa := fun j ↦ (H'.2 j).1
  have hc' := convex_hard_hessian_window f' q' (analyticAt_const.mul H'.1)
    (fun j ↦ analyticAt_const.mul (hqa j)) 1
  have hh := convexHull_min (t := {a | ‖fiberHessian N ((realSlice a,z),y)-diagonalHessian k 2‖ < 1})
    (fun a ha ↦ (he a ha z hz).2 y hy) hc' hp
  exact ⟨coefficientObjective_analytic f q H'.1 hqa _,hh,fun j ↦ ⟨hqa j,fun h ↦ (H'.2 j).2 (h.trans hg.le)⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
