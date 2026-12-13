import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRepairTaylorRows

/-! Quadratic growth of the sampled objective bounds the entire quadratic Taylor
form at the minimum. The comparison is made on the shrinking real disk. -/

noncomputable section

open Set Metric Complex MvPolynomial Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_growth_quadratic (q₂ q₃ q₄ : Polynomial ℝ) (hd₂ : q₂.natDegree ≤ 2)
    (hd₃ : q₃.natDegree ≤ 3) (hd₄ : q₄.natDegree ≤ 4) {curv e r : ℝ} (hr : 0 < r)
    (hg : ∀ x, ellipticRadius x ≤ r → curv*ellipticRadius x^2 ≤
      eval x (ellipticRow 2 q₂)+eval x (ellipticRow 3 q₃)+eval x (ellipticRow 4 q₄)+e*ellipticRadius x^5)
    (x : Fin 2 → ℝ) : curv*ellipticRadius x^2 ≤ eval x (ellipticRow 2 q₂) := by
  let s (n : ℕ) := 1/((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs₀ (n) : 0 < s n := by dsimp only [s]; positivity
  let v := ellipticRadius x
  let A := eval x (ellipticRow 2 q₂)
  let B := eval x (ellipticRow 3 q₃)
  let C := eval x (ellipticRow 4 q₄)
  have hl : Tendsto (fun n ↦ A+s n*B+(s n)^2*C+e*(s n)^3*v^5) atTop (𝓝 A) := by
    simpa using (((tendsto_const_nhds (x := A)).add (hs.mul_const B)).add
      ((hs.pow 2).mul_const C)).add (((hs.pow 3).const_mul e).mul_const (v^5))
  have hr' : Tendsto (fun n ↦ s n*v) atTop (𝓝 0) := by simpa using hs.mul_const v
  apply ge_of_tendsto hl
  filter_upwards [hr'.eventually_le_const hr] with n hn
  have hnorm := ellipticRadius_smul (hs₀ n).le x
  have H := hg (s n • x) (hnorm.trans_le hn)
  rw [hnorm,ellipticRow_smul (by decide : 2 ≤ 4) q₂ hd₂,ellipticRow_smul (by decide : 3 ≤ 4) q₃ hd₃,
    ellipticRow_smul (by decide : 4 ≤ 4) q₄ hd₄] at H
  apply (le_of_mul_le_mul_left (a := (s n)^2) _ (sq_pos_of_pos (hs₀ n)))
  dsimp only [A,B,C,v]
  convert H using 1 <;> ring

/-- Comparison with the actual series implies the quartic inequality on the
same real disk. No estimate on complex points outside the Wiener bidisk enters. -/
theorem elliptic_quartic_comparison {f : (Fin 2 → ℂ) → ℂ} {p₂ p₃ p₄ : MvPolynomial (Fin 2) ℝ}
    {E : BidiskWiener} (h₀ : wienerLow E=0) {e curv r c₀ : ℝ} (hE : ‖E‖ ≤ e) (hr : r ≤ 1)
    (hval : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → f (realSlice x) =
      ((c₀+eval x p₂+eval x p₃+eval x p₄:ℝ):ℂ) + wienerEval E ((x 0:ℂ),(x 1:ℂ)))
    (hg : ∀ x, ellipticRadius x ≤ r → curv*ellipticRadius x^2 ≤ (f (realSlice x)).re-c₀)
    (x : Fin 2 → ℝ) (hx : ellipticRadius x ≤ r) :
    curv*ellipticRadius x^2 ≤ eval x p₂+eval x p₃+eval x p₄+6*e*ellipticRadius x^5 := by
  let z : ℂ × ℂ := ((x 0:ℂ),(x 1:ℂ))
  have hz : ‖z‖ ≤ ellipticRadius x := max_le
    (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 0).trans (norm_le_ellipticRadius x))
    (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 1).trans (norm_le_ellipticRadius x))
  have hh := quintic_wiener_eval_norm E h₀ (hz.trans (hx.trans hr))
  have he : 0 ≤ e := (norm_nonneg _).trans hE
  have hB : (wienerEval E z).re ≤ 6*e*ellipticRadius x^5 := by
    refine ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hh)).trans ?_
    gcongr
  have H := hg x hx
  rw [hval x ((norm_le_ellipticRadius _).trans (hx.trans hr)),Complex.add_re,Complex.ofReal_re] at H
  change _ ≤ (c₀+eval x p₂+eval x p₃+eval x p₄)+(wienerEval E z).re-c₀ at H
  linarith only [H,hB]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
