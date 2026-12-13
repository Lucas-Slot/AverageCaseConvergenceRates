import OptimalConvergenceRates.AverageCase.UpperBounds.StereographicLipschitz

/-!
# Compactness principle for the exterior gap

If a continuous centered polynomial has a quantitative lower bound on the boundary of every
fixed-radius ball around its finitely many spherical local minima, then the same bound holds
outside the corresponding open balls.  An interior minimizer of the compact complement would
itself be one of the indexed local minima, which is impossible.
-/

open Set Metric MvPolynomial

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open QuarticConvergence SphereBallTransfers

theorem centered_eval_lower_outside_localMinimizerBalls
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hfinite : (sphereLocalMinimizerSet p).Finite)
    {r beta : ℝ} (hr : 0 < r)
    (hboundary : ∀ c ∈ sphereLocalMinimizerSet p,
      ∀ x ∈ sphereSet n, dist x c = r →
        beta ≤ MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p))) :
    ∀ x ∈ sphereSet n,
      (∀ c ∈ sphereLocalMinimizerSet p, r ≤ dist x c) →
      beta ≤ MvPolynomial.eval x (p - MvPolynomial.C (spherePolyMin p)) := by
  let U : Set (Fin n → ℝ) :=
    ⋃ c ∈ sphereLocalMinimizerSet p, Metric.ball c r
  let C : Set (Fin n → ℝ) :=
    ⋃ c ∈ sphereLocalMinimizerSet p, Metric.closedBall c r
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_iUnion fun c ↦ isOpen_iUnion fun _hc ↦ Metric.isOpen_ball
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact hfinite.isClosed_biUnion fun c _hc ↦ Metric.isClosed_closedBall
  have hKcompact : IsCompact (sphereSet n \ U) :=
    sphereSet_compact.of_isClosed_subset
      (sphereSet_isClosed.inter hUopen.isClosed_compl) fun _ hx ↦ hx.1
  intro x hx hout
  have hxU : x ∉ U := by
    intro hxmem
    rcases Set.mem_iUnion.mp hxmem with ⟨c, hxc⟩
    rcases Set.mem_iUnion.mp hxc with ⟨hc, hball⟩
    exact (not_lt_of_ge (hout c hc)) (Metric.mem_ball.mp hball)
  have hKnonempty : (sphereSet n \ U).Nonempty := ⟨x, hx, hxU⟩
  obtain ⟨x0, hx0, hx0min⟩ := hKcompact.exists_isMinOn hKnonempty
    (MvPolynomial.continuous_eval
      (p - MvPolynomial.C (spherePolyMin p))).continuousOn
  have hbeta0 : beta ≤
      MvPolynomial.eval x0 (p - MvPolynomial.C (spherePolyMin p)) := by
    by_cases hx0C : x0 ∈ C
    · rcases Set.mem_iUnion.mp hx0C with ⟨c, hxc⟩
      rcases Set.mem_iUnion.mp hxc with ⟨hc, hclosedBall⟩
      have hnotBall : x0 ∉ Metric.ball c r := by
        intro hball
        exact hx0.2 (by
          dsimp [U]
          exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, hball⟩⟩)
      have hdist : dist x0 c = r := by
        apply le_antisymm (Metric.mem_closedBall.mp hclosedBall)
        exact not_lt.mp (fun h ↦ hnotBall (Metric.mem_ball.mpr h))
      exact hboundary c hc x0 hx0.1 hdist
    · have hx0Compl : x0 ∈ Cᶜ := by simpa using hx0C
      have hnear : ∀ᶠ y in nhdsWithin x0 (sphereSet n), y ∈ Cᶜ :=
        Filter.Eventually.filter_mono inf_le_left
          (hCclosed.isOpen_compl.mem_nhds hx0Compl)
      have hlocal : IsLocalMinOn (fun y ↦ MvPolynomial.eval y p) (sphereSet n) x0 := by
        rw [IsLocalMinOn, IsMinFilter]
        filter_upwards [hnear, self_mem_nhdsWithin] with y hyC hySphere
        have hyU : y ∉ U := by
          intro hy
          rcases Set.mem_iUnion.mp hy with ⟨c, hyc⟩
          rcases Set.mem_iUnion.mp hyc with ⟨hc, hyball⟩
          apply hyC
          dsimp [C]
          exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc,
            Metric.ball_subset_closedBall hyball⟩⟩
        have hcentered := hx0min ⟨hySphere, hyU⟩
        simpa [MvPolynomial.eval_sub, MvPolynomial.eval_C] using hcentered
      have hx0local : x0 ∈ sphereLocalMinimizerSet p := ⟨hx0.1, hlocal⟩
      apply False.elim
      apply hx0C
      dsimp [C]
      exact Set.mem_iUnion.mpr ⟨x0, Set.mem_iUnion.mpr ⟨hx0local, by
        rw [Metric.mem_closedBall, dist_self]
        exact hr.le⟩⟩
  exact hbeta0.trans (hx0min ⟨hx, hxU⟩)

end OptimalConvergenceRates.AverageCase.UpperBounds
