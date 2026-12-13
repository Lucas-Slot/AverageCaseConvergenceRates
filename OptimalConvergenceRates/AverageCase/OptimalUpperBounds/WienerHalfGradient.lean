import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerGradientSeries

/-! On the half-size bidisk both first derivatives of an arbitrary real
Wiener series have Wiener norm bounded by the original coefficient norm. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wiener_half_gradient (F : BidiskWiener) :
    ∃ G : WienerPair, ‖G‖ ≤ ‖F‖ ∧
      HasWienerGradient (fun z : ℂ × ℂ ↦ wienerEval F (z.1/2,z.2/2)) G := by
  let c (i : ℕ × ℕ) := F i / 2^(i.1+i.2)
  let A (i : ℕ × ℕ) := c i • seriesMonomial i
  let B (i : ℕ × ℕ) := monomialGradient i (c i)
  have hc (i : ℕ × ℕ) : ‖c i‖ = ‖F i‖ / 2^(i.1+i.2) := by simp [c,norm_div,norm_pow]
  have hnum (n : ℕ) : (n : ℝ) ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith only [ih,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  have hA (i : ℕ × ℕ) : ‖A i‖ ≤ ‖F i‖ := by
    simp only [A, norm_smul, norm_seriesMonomial, mul_one, hc]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hB (i : ℕ × ℕ) : ‖B i‖ ≤ ‖F i‖ := by
    apply (monomialGradient_norm i (c i)).trans
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnum (i.1+i.2)) (norm_nonneg _)
  have hAs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hA (coefficient_norm_sum F).summable
  have hBs := Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) hB (coefficient_norm_sum F).summable
  have H := HasWienerGradient.tsum hAs.of_norm hBs (fun i ↦ wiener_monomial_gradient i (c i))
  refine ⟨∑' i, B i,(norm_tsum_le_tsum_norm hBs).trans
    (hasSum_le hB hBs.hasSum (coefficient_norm_sum F)),?_⟩
  have he (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
      wienerEval (∑' i, A i) z = wienerEval F (z.1/2,z.2/2) := by
    rw [wienerEval_tsum hAs.of_norm hz]
    apply tsum_congr
    intro i
    change wienerCharacter z hz (c i • seriesMonomial i) = _
    simp [c,wienerCharacter,bidiskMonomial,Complex.real_smul,div_pow,pow_add]
    <;> ring
  intro z hz
  apply (H z hz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw using
    (he w (mem_ball_zero_iff.mp hw).le).symm

theorem HasWienerGradient.vertical {f : ℂ × ℂ → ℂ} {g : WienerPair}
    (hf : HasWienerGradient f g) {x y : ℂ} (h : ‖(x,y)‖ < 1) :
    HasDerivAt (fun v ↦ f (x,v)) (wienerEval g.2 (x,y)) y := by
  have hh := (hf _ h).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  simpa [Function.comp_def] using hh

theorem wiener_quarter_vertical (F : BidiskWiener) :
    ∃ G : BidiskWiener, ‖G‖ ≤ ‖F‖/2 ∧ ∀ x y : ℂ, ‖x‖ < 2 → ‖y‖ < 2 →
      HasDerivAt (fun v ↦ wienerEval F (x/4,v/4)) (wienerEval G (x/2,y/2)) y := by
  obtain ⟨g,hg,H⟩ := wiener_half_gradient F
  refine ⟨(1/2 : ℝ) • g.2,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [(le_max_right ‖g.1‖ ‖g.2‖).trans hg]
  intro x y hx hy
  have hh {a : ℂ} (ha : ‖a‖ < 2) : ‖a/2‖ < 1 := by rw [norm_div]; norm_num; linarith
  have hz : ‖(x/2,y/2)‖ < 1 := max_lt (hh hx) (hh hy)
  have hd := (H.vertical hz).comp y ((hasDerivAt_id y).div_const 2)
  change HasDerivAt (fun v : ℂ ↦ wienerEval F (x/2/2,v/2/2))
    (wienerEval g.2 (x/2,y/2)*(1/2)) y at hd
  have he (v : ℂ) : v/2/2=v/4 := by ring
  simp only [he] at hd
  rw [←wienerCharacter_eval _ hz.le, map_smul,wienerCharacter_eval,Complex.real_smul]
  push_cast
  convert hd using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
