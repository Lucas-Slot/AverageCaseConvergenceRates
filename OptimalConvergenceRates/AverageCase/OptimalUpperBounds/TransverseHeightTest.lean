import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseTerminalSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerContactPullback

/-! A true perturbed transverse pencil in the protected range has local
squares at an exponentially small height. The matrix degree is retained
in both the number of factors and their complex amplitude. -/

noncomputable section

open Set Metric Complex Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_height_test {d : TransversePencilData} {N : ℕ} {a : ℝ}
    (h : TransverseFlowDomain d N a) (hc : d.HasCoreGradient)
    (hE : HasWienerGradient (wienerEval d.E) (d.Ex,d.Ey))
    (p : ℝ[X]) (hp : p.natDegree ≤ 4)
    (hCv : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 → wienerEval d.C (x,y) = ((p.eval x : ℝ) : ℂ))
    (hC : ∀ x : ℝ, |x| ≤ 1/4 → |p.eval x| ≤ (x^2+d.t^2)/128)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (wienerEval (d.core+d.E) (x,y)).re) :
    ∃ m ≤ 8*(N+5)+1, LocalSquareFactors (fun z : Fin 2 → ℂ ↦ wienerEval (d.core+d.E) (z 0,z 1))
      (1/16) ((3/4)^(N+3)) (384*9^(N+4)) m := by
  obtain ⟨s,hs,Y,hY,H⟩ := transverse_normal_form h hc hE
  let F := d.core+d.E
  let Q := d.core+transversePolynomial N d.t s
  let θ : ℝ := (3/4)^(N+3)
  let ε := θ*a
  have ha := h.radius_nonneg
  have hN := mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) ha
  have ha' : a ≤ 1/1024 := by linarith only [h.radius,hN,ha,h.scale_le]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ ≤ 1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
  have he : 0 ≤ ε := mul_nonneg hθ.le ha
  have he' : ε ≤ θ/1024 := (mul_le_mul_of_nonneg_left ha' hθ.le).trans_eq (by ring)
  have hy : ‖Y-(1/2 : ℝ) • bidiskVariables‖ ≤ 1/256 := hY.trans (by norm_num)
  have ht (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) : ‖Complex.exp (wienerEval 0 z)*wienerEval Q (pairCharacter z hz Y) -
      wienerEval F ((1/2 : ℝ) • z)‖ ≤ ε := by
    have h₀ : wienerEval 0 z = 0 := (wienerCharacter z hz).map_zero
    simpa only [h₀,Complex.exp_zero,one_mul] using H z hz
  have hnn := contact_image_nonnegative 0 Y (wienerEval F) (wienerEval Q) he (by simp) hy hn ht
  obtain ⟨m,hm,hw⟩ := transverse_terminal_squares h s hs p hp (show 0 ≤ 3*ε by positivity)
    (show 3*ε ≤ 1 by linarith only [he',hθ']) hCv hC hnn
  have hc' := wiener_contact_pullback F Q 0 Y (by simp) hy (show 0 ≤ 3*ε by positivity)
    (show 0 ≤ 32*(2*3^(N+4) : ℝ)^2 by positivity) (show 0 < θ/2 by positivity)
    (show ε+3*ε*3 ≤ θ/2 by linarith only [he',hθ]) ht hw
  refine ⟨m+1,by omega,?_⟩
  rw [show 2*(θ/2) = θ by ring] at hc'
  apply hc'.mono le_rfl (max_le ?_ ?_)
  · have hh : 1 ≤ (9 : ℝ)^(N+4) := one_le_pow₀ (by norm_num)
    linarith only [hh,hθ']
  · rw [mul_pow,← pow_mul, Nat.mul_comm (N+4) 2,pow_mul]
    norm_num <;> ring_nf <;> exact le_rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
