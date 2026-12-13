import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UniformParentChart

/-! Simultaneous choice of a protected point, a nested flag, and a
uniform holomorphic hard-metric chart for a genuine planar stop. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stopped_parent_coordinates_with_graph (n : ℕ) {c B K : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hK : 0 ≤ K) :
    ∃ L A δ M q J' : ℝ, 1 ≤ L ∧ 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ 0 < q ∧ q ≤ 1 ∧ 1 ≤ J' ∧
      ∀ {P : StoppingInput n} {T : StoppingInput 2}, ReachesStoppedResidual c B P T →
        P.K ≤ K → P.r ≤ (T.L:ℝ) →
        let a : ℝ := T.L
        let r := P.r
        let σ := r/a
        ∃ (x : Fin n → ℝ) (W V : RealFrame n), ‖x‖ ≤ (P.L:ℝ)/2 ∧
          StoppedFlagAt P x W L A r (planarShellScale P T c) ∧ HardBlockAt P T x W c ∧
          TerminalGraphAt P T x W q J' ∧
          (∀ i, frameColumn V i = parentWidth a (fun j ↦ frameJet P x W (secondAxes j j)) i • frameColumn W i) ∧
          |(a^4)⁻¹*realChartValue P.f x| ≤ B^4*σ^4 ∧
          (∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3) ∧
          (∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2) ∧
          (∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0) ∧
          AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)) ∧
          ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M := by
  let J := max K (B/(c/2)^4)
  obtain ⟨L,A,q,J',hL,hA,hq,hq₁,hJ',H⟩ := protected_stopped_path_flag_with_graph n hc hB (hK.trans (le_max_left ..) : 0 ≤ J) (le_max_right ..)
  let D := L*max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹
  let G := max (B^4) (max A 1)
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans (le_max_left ..))
  have hG : 0 ≤ G := (pow_nonneg (zero_le_one.trans hB) _).trans (le_max_left ..)
  obtain ⟨δ,M,hδ,hδ₁,hM,hchart⟩ := uniform_parent_chart n hK hD hG
  refine ⟨L,A,δ,M,q,J',hL,hA,hδ,hδ₁,hM,hq,hq₁,hJ',?_⟩
  intro P T path hPK hr a r σ
  have ha : 0 < a := T.radius_pos
  have hσ : 0 ≤ σ := div_nonneg P.threshold_pos.le ha.le
  have hσ' : σ ≤ 1 := (div_le_one ha).mpr hr
  obtain ⟨hra,ha₁,_,hshell,_⟩ := planarShellScale_bounds path hc
  obtain ⟨x,W,Hw,Hb,hx,Hg⟩ := H path (hPK.trans (le_max_left ..)) le_rfl hra ha₁ (fun _ ↦ hshell)
  obtain ⟨V,hcol,hV,hval,hgrad,hsoft,hhard,_⟩ := planar_parent_jets hc (zero_le_one.trans hL) Hw Hb
    path.terminal.2.2.2 (zero_le_one.trans hB) path.terminal.2.2.1 hA.le
  have hbounded (i j : Fin n) : |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ G := by
    by_cases hi : i.val < 2
    · exact (hsoft i j hi).trans ((mul_le_of_le_one_right hA.le (pow_le_one₀ hσ hσ')).trans
        ((le_max_left ..).trans (le_max_right ..)))
    · rw [hhard i j (by omega)]
      split_ifs
      · exact abs_one.le.trans ((le_max_right ..).trans (le_max_right ..))
      · simpa using hG
  obtain ⟨hg,hM'⟩ := hchart P ha (path.radius_le hc) hPK x hx V hV
    ((le_abs_self _).trans (hval.trans ((mul_le_of_le_one_right (pow_nonneg (zero_le_one.trans hB) _) (pow_le_one₀ hσ hσ')).trans
      (le_max_left ..)))) hbounded
  exact ⟨x,W,V,hx,Hw,Hb,Hg,hcol,hval,hgrad,hsoft,hhard,hg,hM'⟩

theorem stopped_parent_coordinates (n : ℕ) {c B K : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hK : 0 ≤ K) :
    ∃ L A δ M : ℝ, 1 ≤ L ∧ 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧
      ∀ {P : StoppingInput n} {T : StoppingInput 2}, ReachesStoppedResidual c B P T →
        P.K ≤ K → P.r ≤ (T.L:ℝ) →
        let a : ℝ := T.L
        let r := P.r
        let σ := r/a
        ∃ (x : Fin n → ℝ) (W V : RealFrame n), ‖x‖ ≤ (P.L:ℝ)/2 ∧
          StoppedFlagAt P x W L A r (planarShellScale P T c) ∧ HardBlockAt P T x W c ∧
          (∀ i, frameColumn V i = parentWidth a (fun j ↦ frameJet P x W (secondAxes j j)) i • frameColumn W i) ∧
          |(a^4)⁻¹*realChartValue P.f x| ≤ B^4*σ^4 ∧
          (∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3) ∧
          (∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2) ∧
          (∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j)=if i=j then 1 else 0) ∧
          AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)) ∧
          ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M := by
  obtain ⟨L, A, δ, M, q, J, hL, hA, hδ, hδ₁, hM, _, _, _, H⟩ :=
    stopped_parent_coordinates_with_graph n hc hB hK
  refine ⟨L, A, δ, M, hL, hA, hδ, hδ₁, hM, ?_⟩
  intro P T path hPK hr
  obtain ⟨x, W, V, hx, hw, hh, _, hrest⟩ := H path hPK hr
  exact ⟨x, W, V, hx, hw, hh, hrest⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
