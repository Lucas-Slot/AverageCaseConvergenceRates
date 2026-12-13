import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryConicProfile

/-! On the stationary hyperbola the trace is uniformly close to a function
holomorphic in the horizontal disk. The error is controlled by the pure
error, the neck times the mixed error, and the square of the mixed error. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wiener_quarter_vertical_growth (F : BidiskWiener) {x y : ℂ} (hx : ‖x‖ < 2)
    (hy : ‖y‖ ≤ 3/2) :
    ‖wienerEval F (x/4,y/4)-wienerEval F (x/4,0)‖ ≤ (‖F‖/2)*‖y‖ := by
  obtain ⟨G,hG,H⟩ := wiener_quarter_vertical F
  let f (z : ℂ) := wienerEval F (x/4,z/4)
  have hd (z : ℂ) (hz : z ∈ closedBall 0 (3/2)) :
      HasDerivAt f (wienerEval G (x/2,z/2)) z :=
    H x z hx ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
  have hb (z : ℂ) (hz : z ∈ closedBall 0 (3/2)) : ‖deriv f z‖ ≤ ‖F‖/2 := by
    rw [(hd z hz).deriv]
    apply (wienerEval_norm G _).trans hG
    have hh := mem_closedBall_zero_iff.mp hz
    apply max_le <;> change ‖_/2‖ ≤ (1 : ℝ) <;> rw [norm_div] <;> norm_num <;> linarith
  have hh := (convex_closedBall (0 : ℂ) (3/2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ (hd z hz).differentiableAt) hb (mem_closedBall_self (by norm_num : (0:ℝ) ≤ 3/2))
    (mem_closedBall_zero_iff.mpr hy)
  simpa [f] using hh

theorem stationary_trace_budget {u α β s : ℝ} (hu : 0 ≤ u) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : 0 < s) (hsmall : α ≤ s^2) (hb : u ≤ (α/s+β)/4) :
    u^2+α+(β/2)*(s+u) ≤ 2*(α+s*β+β^2) := by
  have hq : (α/s)^2 ≤ α := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hα]
  have u₂ := pow_le_pow_left₀ hu hb 2
  nlinarith only [sq_nonneg (α/s-β),sq_nonneg (u-β),u₂,hq,hα,sq_nonneg β,
    mul_nonneg hs.le hβ]

theorem stationary_conic_trace (A B : BidiskWiener) {a : ℝ} (ha : a ≠ 0)
    (hsmall : ‖A‖/a^2+‖B‖/|a| ≤ 1/2) :
    ∃ D : BidiskWiener, ‖D‖ ≤ (‖A‖/a^2+‖B‖/|a|)/4 ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
        let d := wienerEval D (x,y)
        ∀ P : ℂ → ℂ,
          HasDerivAt (fun v ↦ conicPerturbation a P A B x (v+wienerEval D (x,v))) 0 y ∧
          ‖conicPerturbation a P A B x (y+d)-(P x+x*wienerEval B (x/4,0))‖ ≤
            2*(‖A‖+|a| *‖B‖+‖B‖^2) := by
  obtain ⟨D,hD,H⟩ := stationary_conic_profile A B ha hsmall
  refine ⟨D,hD,?_⟩
  intro x y hx hy he d P
  obtain ⟨hxd,hder⟩ := H x y hx hy he
  refine ⟨hder P,?_⟩
  have hd : ‖d‖ ≤ 1/8 := (wienerEval_norm D (max_le hx.le hy.le)).trans (by linarith)
  have hyd : ‖y+d‖ ≤ 3/2 := (norm_add_le ..).trans (by linarith)
  have hpair : ‖(x/4,(y+d)/4)‖ ≤ 1 := by
    apply max_le <;> change ‖_/4‖ ≤ (1:ℝ) <;> rw [norm_div] <;> norm_num <;> linarith
  have hb := wiener_quarter_vertical_growth B (by linarith : ‖x‖ < 2) hyd
  have hmul : ‖x‖*‖y+d‖ ≤ |a|+‖x*d‖ := by
    rw [←norm_mul,mul_add,he]
    simpa using norm_add_le (-(a:ℂ)) (x*d)
  have hmix : ‖x*(wienerEval B (x/4,(y+d)/4)-wienerEval B (x/4,0))‖ ≤ (‖B‖/2)*(|a|+‖x*d‖) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hmul (norm_nonneg B)])
  have heq : conicPerturbation a P A B x (y+d)-(P x+x*wienerEval B (x/4,0)) =
      (x*d)^2+wienerEval A (x/4,(y+d)/4)+x*(wienerEval B (x/4,(y+d)/4)-wienerEval B (x/4,0)) := by
    unfold conicPerturbation
    rw [mul_add,he]
    ring
  rw [heq]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl (wienerEval_norm A hpair))) hmix).trans
  rw [norm_pow]
  apply stationary_trace_budget (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (abs_pos.mpr ha) _ hxd
  rw [sq_abs]
  exact (div_le_one (sq_pos_of_ne_zero ha)).mp (by linarith only [hsmall,div_nonneg (norm_nonneg B) (abs_nonneg a)])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
