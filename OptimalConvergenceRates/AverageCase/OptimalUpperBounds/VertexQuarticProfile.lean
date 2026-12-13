import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexHeightContact

/-! The retained horizontal quartic gives all four contact jets, with
the height and slopes read from its ordinary Taylor coefficients. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_quartic_gradient (R : BidiskWiener) :
    HasWienerGradient (wienerEval (vertexCutoff 4 R)) (vertexCutoffDerivative 4 R,0) := by
  let G (j : ℕ) := wiener_monomial_gradient (j,0) (R (j,0))
  have h := ((((G 0).add_series (G 1)).add_series (G 2)).add_series (G 3)).add_series (G 4)
  simpa [vertexCutoff_finite,vertexCutoffDerivative_finite,sum_range_succ,
    monomialGradient,Prod.mk_add_mk,smul_smul] using h

/-- A nonpositive constant already satisfies the upper height inequality. -/
theorem failed_quartic_height_contact (N : ℕ) (b : ℝ) (R E : BidiskWiener) (G : WienerPair)
    (hR : ‖R‖ ≤ 1) (hc : |R (2,0)| ≤ 1/4) (hg : HasWienerGradient (wienerEval E) G)
    {q₀ q₁ : ℝ} (hE : ‖E‖ ≤ q₁) (hG : ‖G‖ ≤ q₁)
    (hv : ‖wienerVertical E‖ ≤ q₀) (hvy : ‖wienerVertical G.2‖ ≤ q₀)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 →
      0 ≤ (wienerEval (vertexPencil b (vertexCutoff 4 R) E) (x,y)).re)
    (hfail : ¬ ∃ H : ℝ, 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧ LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ wienerEval (vertexPencil b (vertexCutoff 4 R) E) (z 0,z 1))
      (1/16) H 384 4) :
    R (0,0) ≤ 2^80*(N+2 : ℝ)^4*(b^2+q₀+q₁^2) := by
  have hq₀ := (norm_nonneg _).trans hv
  by_cases hm : 0 < R (0,0)
  · let d : VertexPencilData := ⟨Real.sqrt (R (0,0)), R (1,0)/2, R (2,0), b,
      vertexCutoff 4 R,vertexCutoffDerivative 4 R,E,G.1,G.2⟩
    have hs : d.t^2 = R (0,0) := Real.sq_sqrt hm.le
    have ht : d.t ≤ 1 := Real.sqrt_le_one.mpr ((le_abs_self _).trans
      ((lp.norm_apply_le_norm one_ne_zero R (0,0)).trans hR))
    have hj : d.HasVertexJets := by
      constructor <;> dsimp [d] <;> norm_num [vertexCutoff_finite,
        vertexCutoffDerivative_finite,sum_range_succ,smul_smul,Real.sq_sqrt hm.le,mul_comm] <;> congr 1 <;> ring
    have hC : ‖vertexCutoff 4 R‖ ≤ 1 :=
      ((vertexCutoff 4).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (vertexCutoff_norm _)).trans hR)
    have hCx : ‖vertexCutoffDerivative 4 R‖ ≤ 12 := by
      apply ((vertexCutoffDerivative 4).le_opNorm _).trans
      have hh := mul_le_mul (vertexCutoffDerivative_norm 4) hR (norm_nonneg R) (by norm_num)
      exact hh.trans (by norm_num)
    have hline : wienerLine (vertexCutoff 4 R) = vertexCutoff 4 R := by
      simp [vertexCutoff_finite]
    have H := failed_vertex_height_contact (d := d) N (Real.sqrt_pos.mpr hm) ht hC hCx hc hj
      hline (vertex_quartic_gradient R) hg hn hE ((le_max_left ..).trans hG)
      ((le_max_right ..).trans hG) hv hvy hfail
    exact hs ▸ H
  · exact (le_of_not_gt hm).trans (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
