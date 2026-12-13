import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerEvaluation
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-! A bounded complex disk function gives two real Wiener series after
compression to a fixed smaller radius. The series can be placed on either
coordinate axis of the bidisk, with the same coefficient norm bounds. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerEval_conj (F : BidiskWiener) (x y : ℂ) :
    wienerEval F (conj x, conj y) = conj (wienerEval F (x,y)) := by
  simp [wienerEval, Complex.conj_tsum, bidiskMonomial, Complex.real_smul]

private theorem disk_quarter_coefficients {f : ℂ → ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖f z‖ ≤ M) :
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ M*(1/2 : ℝ)^n) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun n ↦ c n*z^n) (f (z/4)) := by
  let c (n : ℕ) := (1/4 : ℂ)^n * iteratedDeriv n f 0 / n.factorial
  have hd : DiffContOnCl ℂ f (ball 0 (1/2)) := DiffContOnCl.mk_ball
    (hf.differentiableOn.mono ball_subset_closedBall) hf.continuousOn
  refine ⟨c,?_,?_⟩
  · intro n
    have H := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num : (0 : ℝ) < 1/2)
      hd (fun z hz ↦ hb z (sphere_subset_closedBall hz))
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    simp only [c,norm_div,norm_mul,norm_pow,one_div,norm_inv,norm_ofNat,Complex.norm_natCast]
    calc
      _ ≤ ((4 : ℝ)⁻¹)^n * ((n.factorial : ℝ)*M/(1/2)^n) / n.factorial := by gcongr
      _ = M*(1/2 : ℝ)^n := by
        rw [show (4 : ℝ)⁻¹ ^ n = (1/2 : ℝ)^n*(1/2 : ℝ)^n by rw [← mul_pow]; norm_num]
        field_simp
      _ = _ := by rw [one_div]
  · intro z hz
    have hz' : z/4 ∈ ball (0 : ℂ) (1/2) := mem_ball_zero_iff.mpr (by
      rw [norm_div]; norm_num; linarith)
    have H := Complex.hasSum_taylorSeries_on_ball hd.differentiableOn hz'
    apply H.congr_fun
    intro n
    simp only [c,sub_zero,smul_eq_mul,div_pow,one_div,inv_pow,div_eq_mul_inv]
    ring

theorem complex_disk_wiener_factors (horizontal : Bool) {f : ℂ → ℂ} {M : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/2))) (hb : ∀ z ∈ closedBall (0 : ℂ) (1/2), ‖f z‖ ≤ M) :
    ∃ A B : BidiskWiener, ‖A‖ ≤ 2*M ∧ ‖B‖ ≤ 2*M ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        f ((if horizontal then x else y)/4) = wienerEval A (x,y)+I*wienerEval B (x,y) := by
  obtain ⟨c,hc,hs⟩ := disk_quarter_coefficients hf hb
  let i (n : ℕ) : ℕ × ℕ := if horizontal then (n,0) else (0,n)
  let V (d : ℕ → ℝ) (n : ℕ) : BidiskWiener := d n • seriesMonomial (i n)
  have hgeom : HasSum (fun n : ℕ ↦ M*(1/2 : ℝ)^n) (2*M) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).mul_left M using 1
    ring
  have hsV (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ ‖c n‖) :
      Summable (fun n ↦ ‖V d n‖) ∧ ‖∑' n, V d n‖ ≤ 2*M := by
    have H (n : ℕ) : ‖V d n‖ ≤ M*(1/2 : ℝ)^n := by
      simpa only [V,norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs] using (hd n).trans (hc n)
    have hu := hgeom.summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) H
    exact ⟨hu,(norm_tsum_le_tsum_norm hu).trans (hasSum_le H hu.hasSum hgeom)⟩
  let u (n : ℕ) := (c n).re
  let v (n : ℕ) := (c n).im
  obtain ⟨hu,hu'⟩ := hsV u (fun n ↦ abs_re_le_norm _)
  obtain ⟨hv,hv'⟩ := hsV v (fun n ↦ abs_im_le_norm _)
  refine ⟨∑' n, V u n,∑' n, V v n,hu',hv',?_⟩
  intro x y hx hy
  let z := if horizontal then x else y
  have hz : ‖z‖ ≤ 1 := by cases horizontal <;> assumption
  have hxy : ‖(x,y)‖ ≤ 1 := max_le hx hy
  have hEv (d : ℕ → ℝ) (n : ℕ) : wienerCharacter (x,y) hxy (V d n) = (d n : ℂ)*z^n := by
    simp only [V,map_smul,wienerCharacter,coefficientSeriesLift_monomial,Complex.real_smul]
    cases horizontal <;> simp [i,z,bidiskMonomial]
  have hEval (d : ℕ → ℝ) (hd : Summable (V d)) :
      HasSum (fun n ↦ (d n : ℂ)*z^n) (wienerEval (∑' n, V d n) (x,y)) := by
    simpa only [hEv,wienerCharacter_eval] using (wienerCharacter (x,y) hxy).hasSum hd.hasSum
  have H := (hEval u hu.of_norm).add ((hEval v hv.of_norm).mul_left I)
  apply (hs z hz).unique
  apply H.congr_fun
  intro n
  change c n*z^n = (u n : ℂ)*z^n+I*((v n : ℂ)*z^n)
  calc
    _ = ((u n : ℂ)+(v n : ℂ)*I)*z^n := congrArg (· * z^n) (re_add_im _).symm
    _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
