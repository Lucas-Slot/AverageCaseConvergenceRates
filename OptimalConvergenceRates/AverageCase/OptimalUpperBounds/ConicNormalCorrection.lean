import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerHalfGradient

/-! A sum of horizontal and vertical disk factors on the smooth conic
extends with zero normal derivative. The price of the vertical component
is proportional to the reciprocal of the neck parameter. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def diagonalWiener (F : BidiskWiener) (s t : ℝ) :=
  wienerSubst F (s • bidiskVariables.1,t • bidiskVariables.2)

theorem diagonalWiener_bound (F : BidiskWiener) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ‖diagonalWiener F s t‖ ≤ ‖F‖ := by
  apply wienerSubst_norm
  simpa [Prod.norm_def, bidiskVariables, norm_smul,Real.norm_eq_abs] using max_le hs ht

theorem diagonalWiener_eval (F : BidiskWiener) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (diagonalWiener F s t) z = wienerEval F ((s:ℂ)*z.1,(t:ℂ)*z.2) := by
  have H := pairCharacter_variables hz
  have h₀ : wienerCharacter z hz bidiskVariables.1 = z.1 := congrArg Prod.fst H
  have h₁ : wienerCharacter z hz bidiskVariables.2 = z.2 := congrArg Prod.snd H
  unfold diagonalWiener
  rw [wienerSubst_eval _ _ hz]
  · simp only [←wienerCharacter_eval _ hz,map_smul,Complex.real_smul,h₀,h₁]
  · simpa [Prod.norm_def,bidiskVariables,norm_smul,Real.norm_eq_abs] using max_le hs ht

theorem conic_normal_correction (A N : BidiskWiener) {a : ℝ} (ha : a ≠ 0) :
    ∃ G : BidiskWiener, ‖G‖ ≤ ‖A‖ + (2+|a|⁻¹)*‖N‖ ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
        wienerEval G (x,y) = wienerEval A (x/2,0)+wienerEval N (0,y/2) ∧
        HasDerivAt (fun v ↦ wienerEval G (x,v)) 0 y := by
  obtain ⟨g,hg,H⟩ := wiener_half_gradient N
  let m := diagonalWiener g.2 0 1
  let u := diagonalWiener A (1/2) 0 + diagonalWiener N 0 (1/2)
  let G := u + (a⁻¹ • wienerShift (1,2) m + wienerShift (0,1) m)
  have hm : ‖m‖ ≤ ‖N‖ := (diagonalWiener_bound g.2 (by norm_num) (by norm_num)).trans ((le_max_right ..).trans hg)
  have hu : ‖u‖ ≤ ‖A‖+‖N‖ := (norm_add_le ..).trans (add_le_add
    (diagonalWiener_bound A (by norm_num) (by norm_num)) (diagonalWiener_bound N (by norm_num) (by norm_num)))
  have hs (i : ℕ × ℕ) : ‖wienerShift i m‖ ≤ ‖N‖ := ((wienerShift i).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm i)).trans hm)
  have hn : ‖a⁻¹ • wienerShift (1,2) m‖ ≤ |a|⁻¹*‖N‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv]
    exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
  refine ⟨G, (norm_add_le ..).trans ?_, ?_⟩
  · have hh := (norm_add_le ..).trans (add_le_add hn (hs (0,1)))
    linarith only [hu,hh]
  intro x y hx hy he
  let n (v : ℂ) := wienerEval N (0,v/2)
  let ν (v : ℂ) := wienerEval g.2 (0,v)
  let p (v : ℂ) := (x*v+(a:ℂ))*(v/(a:ℂ))
  have eval (v : ℂ) (hv : ‖v‖ ≤ 1) : wienerEval G (x,v) =
      wienerEval A (x/2,0)+n v+p v*ν v := by
    have hz : ‖(x,v)‖ ≤ 1 := max_le hx.le hv
    change wienerCharacter (x,v) hz (u+(a⁻¹ • wienerShift (1,2) m+wienerShift (0,1) m)) = _
    simp only [u,map_add,map_smul,Complex.real_smul,wienerCharacter_eval,
      wienerEval_shift _ _ hz,diagonalWiener_eval A (by norm_num : |(1/2 : ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1) hz,
      diagonalWiener_eval N (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(1/2 : ℝ)| ≤ 1) hz,m,
      diagonalWiener_eval g.2 (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(1:ℝ)| ≤ 1) hz]
    simp [p,n,ν,bidiskMonomial,div_eq_mul_inv,mul_comm (2:ℂ)⁻¹ x,mul_comm (2:ℂ)⁻¹ v]
    <;> field_simp [ha] <;> ring
  have hp : p y = 0 := by simp [p,he]
  have hder : HasDerivAt p (-1) y := by
    have hh := (((hasDerivAt_id y).const_mul x).add_const (a:ℂ)).mul ((hasDerivAt_id y).div_const (a:ℂ))
    change HasDerivAt p ((x*1)*(y/(a:ℂ))+(x*y+a)*(1/(a:ℂ))) y at hh
    convert hh using 1
    rw [mul_one,he,neg_add_cancel,zero_mul,add_zero,←mul_div_assoc,he]
    field_simp [ha]
  have hz : ‖((0:ℂ),y)‖ < 1 := max_lt (by simp) hy
  have hv : DifferentiableAt ℂ ν y := (wienerEval_analytic g.2 _ (mem_ball_zero_iff.mpr hz)).differentiableAt.comp y
    (show DifferentiableAt ℂ (fun v : ℂ ↦ ((0:ℂ),v)) y by fun_prop)
  have hd : HasDerivAt n (ν y) y := by simpa [n,ν] using H.vertical hz
  refine ⟨by simpa only [hp,zero_mul,add_zero] using eval y hy.le,?_⟩
  have hh := (hd.const_add (wienerEval A (x/2,0))).add (hder.mul hv.hasDerivAt)
  have hcong := hh.congr_of_eventuallyEq (show (fun v ↦ wienerEval G (x,v)) =ᶠ[𝓝 y] _ by
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with v hv using eval v hv.le)
  simpa [hp] using hcong

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
