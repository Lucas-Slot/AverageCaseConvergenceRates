import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedShellMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaleBudgets

/-! Dyadic localization of the true preceding radius. A uniform estimate on
each separated shell yields the remaining mean with one logarithmic loss. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def separatedShellFailure {n d : ℕ} (K c B r R H V S a : ℝ) (N : ℕ) : Set (Form (n+1) (2*d)) :=
  {G | G.bwNorm ≤ 2 ∧ ∃ (j : Fin (n+1)) (x : Fin n → ℝ) (P : StoppingInput n) (T : StoppingInput 2),
    ‖x‖ ≤ 1 ∧ P.f = translatedChart (permutedForm (pivotPermutation j) G) x ∧ P.K = K ∧ P.r = r ∧
    ReachesStoppedResidual c B P T ∧ S*r < (T.L : ℝ) ∧ (T.L : ℝ) ∈ Ioc (a/2) a ∧ ¬chartCertificate P.f R H V N}

theorem separated_shell_mean {n d : ℕ} {K c B r R V S D C : ℝ} {N : ℕ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (H : ∀ a ∈ Icc r 1,
      (∫⁻ t in Ioo (0:ℝ) (D*r^4), law (n+1) (2*d) (separatedShellFailure K c B r R t V S a N)) ≤
        ENNReal.ofReal (C * (r^14*a^14*(r^5/a)*(r/a)^13))) :
    (∫⁻ t in Ioo (0:ℝ) (D*r^4), law (n+1) (2*d) (separatedPlanarFailureEvent K c B r R t V S N)) ≤
      ENNReal.ofReal ((1+|Real.log r| / Real.log 2)*C*r^32) := by
  let a (j : ℕ) := (2 : ℝ)⁻¹^j
  obtain ⟨m,hm₁,hm₂⟩ := exists_nat_pow_near_of_lt_one hr hr₁ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  let μ := law (n+1) (2*d)
  let E (j : Fin (m+1)) (t : ℝ) : Set (Form (n+1) (2*d)) := separatedShellFailure K c B r R t V S (a j) N
  have he (t : ℝ) : separatedPlanarFailureEvent K c B r R t V S N ⊆ ⋃ j, E j t := by
    rintro G ⟨hG,i,x,P,T,hx,hf,hK,hpr,path,hs,hfail⟩
    have hL : 0 < (T.L : ℝ) := T.radius_pos
    obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hL T.radius_le
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hj : j < m+1 := by
      by_contra! h
      have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) h
      linarith only [hh,hm₁,h₂,hs,le_mul_of_one_le_left hr.le hS]
    refine mem_iUnion.mpr ⟨⟨j,hj⟩,hG,i,x,P,T,hx,hf,hK,hpr,path,hs,⟨?_,h₂⟩,hfail⟩
    simpa [a,pow_succ,div_eq_mul_inv] using h₁
  have hm (j : Fin (m+1)) : Measurable (fun t ↦ μ (E j t)) := by
    apply Antitone.measurable
    intro s t hst
    apply measure_mono
    rintro G ⟨hG,i,x,P,T,hx,hf,hK,hpr,path,hs,ha,hfail⟩
    exact ⟨hG,i,x,P,T,hx,hf,hK,hpr,path,hs,ha,fun h ↦ hfail (h.mono hst)⟩
  have ha (j : Fin (m+1)) : a j ∈ Icc r 1 :=
    ⟨hm₂.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : j.val ≤ m)),
      pow_le_one₀ (by norm_num) (by norm_num)⟩
  have H' (j : Fin (m+1)) := H (a j) (ha j)
  have hc : 0 ≤ C*r^32 := mul_nonneg hC (pow_nonneg hr.le _)
  have hsum : (∑ j : Fin (m+1), C*r^32) ≤ (1+|Real.log r| / Real.log 2)*C*r^32 := by
    have hlog := Real.log_le_log hr hm₂
    rw [Real.log_pow, Real.log_inv] at hlog
    have hm' : (m : ℝ) ≤ |Real.log r| / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by nlinarith [neg_le_abs (Real.log r)])
    calc
      _ = ((m:ℝ)+1)*(C*r^32) := by simp
      _ ≤ (1+|Real.log r| / Real.log 2)*(C*r^32) :=
        mul_le_mul_of_nonneg_right (by linarith only [hm']) hc
      _ = _ := by ring
  calc _ ≤ ∫⁻ t in Ioo (0:ℝ) (D*r^4), ∑ j : Fin (m+1), μ (E j t) := by
         apply lintegral_mono
         intro t
         exact ((measure_mono (he t)).trans (measure_iUnion_le _)).trans_eq (tsum_fintype _)
       _ = ∑ j : Fin (m+1), ∫⁻ t in Ioo (0:ℝ) (D*r^4), μ (E j t) := lintegral_finsetSum _ (fun j _ ↦ hm j)
       _ ≤ ∑ _j : Fin (m+1), ENNReal.ofReal (C*r^32) := by
         apply sum_le_sum
         intro j _
         simpa only [planar_shell_scale (hr.trans_le (ha j).1)] using H' j
       _ = ENNReal.ofReal (∑ _j : Fin (m+1), C*r^32) := (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hc)).symm
       _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
