import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTerminalImage
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerContactPullback

/-! The contact height test on the normalized vertex bidisk. A real
nonnegative perturbed pencil in the protected parameter range has four
bounded real squares after a geometrically small height shift. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_height_test {d : VertexPencilData} {N : ℕ} {K η a : ℝ} (h : VertexFlowDomain d N K η a)
    (hline : wienerLine d.C = d.C) (hC : HasWienerGradient (wienerEval d.C) (d.Cx,0))
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey))
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (wienerEval d.series (x,y)).re) :
    ∃ H : ℝ, 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ wienerEval d.series (z 0,z 1)) (1/16) H (24*K) 4 := by
  obtain ⟨s,hs,A,hA,Y,hY,hval⟩ := vertex_contact_normal_form h hC hE
  let D := d.current 1 s
  let θ : ℝ := (3/4)^(N+3)
  let ε := 3*θ*a
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  have hε : 0 < ε := mul_pos (mul_pos (by norm_num) hθ) h.radius_pos
  have hε' : ε ≤ 3*a := by
    dsimp [ε]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hθ' (by norm_num)).trans_eq
      (mul_one _)) h.radius_pos.le
  have ha := h.radius_small
  have hA' := hA.trans (ha.trans (by norm_num : (1/1024 : ℝ) ≤ 1))
  have hv (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
      ‖Complex.exp (wienerEval A z)*wienerEval D.series (pairCharacter z hz Y) -
        wienerEval d.series ((1/2 : ℝ) • z)‖ ≤ ε := (hval z hz).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hθ.le) h.radius_pos.le)
  have hn' := contact_image_nonnegative A Y (wienerEval d.series) (wienerEval D.series) hε.le hA'
    (hY.trans (ha.trans (by norm_num))) hn hv
  obtain ⟨squares,hsa,hsr⟩ := vertex_image_squares h hline hs (show 0 ≤ 3*ε by positivity)
    (by linarith only [hε',ha]) hn'
  let P (z : Fin 2 → ℂ) := wienerEval D.series (z 0,z 1)
  have H : LocalSquareFactors P (1/8) (3*ε) (2*K+4) 3 := by
    refine ⟨squares,hsa,fun x hx ↦ ?_⟩
    obtain ⟨hr,he⟩ := hsr x hx
    refine ⟨hr,?_⟩
    have hz : ‖(realSlice x 0,realSlice x 1)‖ ≤ 1 := (max_le
      (norm_le_pi_norm (realSlice x) 0) (norm_le_pi_norm (realSlice x) 1)).trans
        ((norm_realSlice_le x).trans (hx.trans (by norm_num)))
    change wienerEval D.series _ + _ = _
    rw [vertex_terminal_value hline s _ hz]; exact he
  have hK := h.one_le
  have hcert := wiener_contact_pullback d.series D.series A Y hA'
    (hY.trans (ha.trans (by norm_num))) (show 0 ≤ 3*ε by positivity)
    (show 0 ≤ 2*K+4 by linarith) (show 0 < 10*ε by positivity)
    (show ε+3*ε*3 ≤ 10*ε by linarith) hv H
  refine ⟨2*(10*ε),by positivity,?_,hcert.mono le_rfl ?_⟩
  · change 2*(10*(3*θ*a)) ≤ θ
    nlinarith only [mul_le_mul_of_nonneg_left ha hθ.le,hθ.le]
  · apply max_le
    · linarith only [ha,hε',hK]
    · linarith only [hK]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
