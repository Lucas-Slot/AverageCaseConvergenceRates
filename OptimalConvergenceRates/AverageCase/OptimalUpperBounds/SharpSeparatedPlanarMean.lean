import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SharpPlanarShell
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SharpShellBudgets

/-! Summing the separated shells gives the sharp physical height integral.
The separation and mean costs are polynomial in the logarithmic truncation. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sharp_separated_height_at_radius (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ (q ε T : ℝ) (p : ℕ), 0 < q ∧ q ≤ c ∧ 0 < ε ∧ 1 ≤ T ∧
    ∀ {r : ℝ}, 0 < r → r ≤ ε →
      let k := quarticShellTruncation h r
      ∃ (V S : ℝ) (N : ℕ), B ≤ V ∧ 3+h+7 ≤ N ∧ (N:ℝ)*V ≤ exp (T*(k+2:ℝ)^p) ∧ S ≤ T*(k+2:ℝ)^p ∧
        (∫⁻ y in Ioo (0:ℝ) (Y*r^4), law ((3+h)+1) (2*d) (separatedPlanarFailureEvent K c B r (q*r) y V S N)) ≤
          ENNReal.ofReal (T*(k+2:ℝ)^p*r^32) := by
  obtain ⟨τ,ε,j₀,D,E,C,G,A,v,u,n₀,hτ,hε,hj₀,hD,hE,hC,hG,hA,hv,shell⟩ :=
    sharp_planar_shell_mean h d hd hK hc hB hY
  let γ := min 1 (j₀^6/256)
  have hγ : 0 < γ := lt_min zero_lt_one (by positivity)
  obtain ⟨T,p,S,V,N,hT,budgets⟩ := sharp_shell_budget_functions h u hB hτ hε hγ hD hE hC hG hA hv
  let q := min c (pathRadiusFraction c (3+h))
  have hq : 0 < q := lt_min hc (pathRadiusFraction_bounds hc _).1
  refine ⟨q,min (1/2) (exp (-(n₀:ℝ))),T,p,hq,min_le_left ..,lt_min (by norm_num) (exp_pos _),hT,?_⟩
  intro r hr hrε k
  let L := A*(k+2:ℝ)^u
  obtain ⟨hS,hSτ,hSu,hSε,hSγ,hVB,hVL,hN,hN',hexp,hSp,hwt⟩ := budgets k
  have hr₁ : r ≤ 1/2 := hrε.trans (min_le_left ..)
  have hlog := abs_log_le_quarticShellTruncation h r
  have hcut := log_le_log hr (hrε.trans (min_le_right ..))
  rw [log_exp] at hcut
  have hnk : n₀ ≤ k := by
    exact_mod_cast (by linarith only [hcut,neg_le_abs (log r),hlog] : (n₀:ℝ) ≤ k)
  have hS₀ := zero_lt_one.trans_le hS
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans hA) (by positivity)
  let W := sharpShellCost h u k D E C G A v L k k
  have hW : 0 ≤ W := by
    dsimp only [W,sharpShellCost]
    positivity [zero_le_one.trans hA,zero_le_one.trans hC,zero_le_one.trans hG,log_nonneg hC]
  have hR' : q*r ≤ pathRadiusFraction c (3+h)*r := mul_le_mul_of_nonneg_right (min_le_right ..) hr.le
  refine ⟨V k,S k,N k,hVB,hN,hexp,hSp,?_⟩
  apply (separated_shell_mean (C:=W) hr (hr₁.trans (by norm_num)) hS hW ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro a ha
    have ha₀ := hr.trans_le ha.1
    rw [planar_shell_scale ha₀]
    by_cases hsep : S k*r < a
    · let l := a/2
      have hl : 0 < l := half_pos ha₀
      have he : 2*l=a := by dsimp only [l]; ring
      have hl₁ : 2*l ≤ 1 := he ▸ ha.2
      have hratio : r/l ≤ 2/S k := (div_le_div_iff₀ hl hS₀).mpr (by linarith only [hsep,he])
      have hu := hratio.trans hSu
      have hmeet := shell hl hl₁ hr hr₁ (hratio.trans hSε) hSτ hnk (le_rfl : L ≤ L)
        ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans hSγ) hR' hVL hN'
      rw [he] at hmeet
      change _ ≤ ENNReal.ofReal ((sharpShellCost h u k D E C G A v L |log (r/l)| |log r|) * r^32) at hmeet
      have hlog' := log_le_log hr (le_div_self hr.le hl (by linarith only [hl₁,hl]))
      have hs : |log (r/l)| ≤ k := by
        rw [abs_of_nonpos (log_nonpos (div_pos hr hl).le hu)]
        linarith only [hlog',hlog,neg_le_abs (log r)]
      exact hmeet.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (sharpShellCost_mono h u k hE hC hG hA hv hL (abs_nonneg _) (abs_nonneg _) hs hlog) (pow_nonneg hr.le _)))
    · have he (y : ℝ) : separatedShellFailure (d:=d) (n:=3+h) K c B r (q*r) y (V k) (S k) a (N k) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro F ⟨_,i,x,P,T,_,_,_,_,_,hsize,hrad,_⟩
        exact hsep (hsize.trans_le hrad.2)
      simp only [he,measure_empty,lintegral_zero,zero_le]
  · have hb := add_le_add_right (div_le_div_of_nonneg_right hlog (log_pos (by norm_num : (1:ℝ) < 2)).le) 1
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hb hW).trans hwt) (pow_nonneg hr.le _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
