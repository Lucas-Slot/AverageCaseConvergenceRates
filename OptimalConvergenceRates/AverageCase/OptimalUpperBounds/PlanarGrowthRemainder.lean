import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryAnalyticDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticMatrixSquares

/-! Analytic factors for the remainder left by the globally nonnegative
quartic in the interior quadratic-growth construction. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem planar_growth_remainder {E : ℂ × ℂ → ℂ} {R M T κ b : ℝ}
    (HE : BinaryDiskFamily E R M) (hT : 0 ≤ T) (hTR : T < R) (hκ : 0 < κ)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hsmall : 4*M/R^2+b*(2*T^2) ≤ κ/8)
    (h₀ : E (0,0)=0) (hx : deriv (fun z : ℂ ↦ E (z,0)) 0 = 0)
    (hy : deriv (fun z : ℂ ↦ E (0,z)) 0 = 0) :
    ∃ p q : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ p (closedBall 0 T) ∧ AnalyticOnNhd ℂ q (closedBall 0 T) ∧
      ∀ z ∈ closedBall 0 T,
        p z^2+q z^2 = E z + (κ:ℂ)*(z.1^2+z.2^2)-(b:ℂ)*(z.1^2+z.2^2)^2 ∧
        ‖p z‖^2 ≤ 5*κ*T^2 ∧ ‖q z‖^2 ≤ 5*κ*T^2 ∧
        (z.1.im=0 → z.2.im=0 → (p z).im=0 ∧ (q z).im=0) := by
  let U := closedBall (0 : ℂ × ℂ) T
  have hi : U ⊆ ball 0 R := closedBall_subset_ball hTR
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := binary_quadratic_division HE (hT.trans_lt hTR) h₀ hx hy
  let u (z : ℂ × ℂ) := z.1^2+z.2^2
  let s (z : ℂ × ℂ) := (b:ℂ)*u z
  have hs : AnalyticOnNhd ℂ s U := fun z _ ↦ analyticAt_const.mul ((analyticAt_fst.pow 2).add (analyticAt_snd.pow 2))
  have hxy (z : ℂ × ℂ) (hz : z ∈ U) : ‖z.1‖ ≤ T ∧ ‖z.2‖ ≤ T :=
    ⟨(le_max_left ..).trans (mem_closedBall_zero_iff.mp hz),(le_max_right ..).trans (mem_closedBall_zero_iff.mp hz)⟩
  have hsb (z : ℂ × ℂ) (hz : z ∈ U) : ‖s z‖ ≤ b*(2*T^2) := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb]
    apply mul_le_mul_of_nonneg_left _ hb
    apply (norm_add_le ..).trans
    simp only [norm_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (hxy z hz).1 2,pow_le_pow_left₀ (norm_nonneg _) (hxy z hz).2 2]
  let a (z : ℂ × ℂ) := (κ:ℂ)+A z-s z
  let b' (z : ℂ × ℂ) := B z/2
  let c (z : ℂ × ℂ) := (κ:ℂ)+C z-s z
  have hnear (z : ℂ × ℂ) (hz : z ∈ U) :
      ‖a z-(κ:ℂ)‖ ≤ κ/8 ∧ ‖b' z‖ ≤ κ/8 ∧ ‖c z-(κ:ℂ)‖ ≤ κ/8 := by
    have H (v : ℂ) (hv : ‖v‖ ≤ 4*M/R^2) : ‖(κ:ℂ)+v-s z-κ‖ ≤ κ/8 := by
      rw [show (κ:ℂ)+v-s z-κ = v-s z by ring]
      exact (norm_sub_le ..).trans ((add_le_add hv (hsb z hz)).trans hsmall)
    refine ⟨H _ (hA.bound _ (hi hz)),?_,H _ (hC.bound _ (hi hz))⟩
    dsimp only [b']
    rw [norm_div]
    norm_num
    nlinarith [hB.bound z (hi hz),mul_nonneg hb (sq_nonneg T)]
  obtain ⟨p,q,hp,hq,H⟩ := analytic_binary_matrix_squares hκ hT a b' c Prod.fst Prod.snd
    (fun z hz ↦ (analyticAt_const.add (hA.analytic z (hi hz))).sub (hs z hz))
    (fun z hz ↦ (hB.analytic z (hi hz)).div_const)
    (fun z hz ↦ (analyticAt_const.add (hC.analytic z (hi hz))).sub (hs z hz))
    (fun _ _ ↦ analyticAt_fst) (fun _ _ ↦ analyticAt_snd) hnear hxy
  refine ⟨p,q,hp,hq,?_⟩
  intro z hz
  obtain ⟨heq,hp',hq',hreal⟩ := H z hz
  refine ⟨?_,hp',hq',?_⟩
  · rw [heq,he z]
    dsimp [a,b',c,s,u]
    ring
  · intro hx' hy'
    have harg : ((z.1.re:ℂ),(z.2.re:ℂ))=z := Prod.ext (Complex.ext (by simp) (by simp [hx'])) (Complex.ext (by simp) (by simp [hy']))
    have real' {f : ℂ × ℂ → ℂ} {N : ℝ} (hf : BinaryDiskFamily f R N) : (f z).im=0 := by
      simpa only [harg] using hf.real z.1.re z.2.re ((harg.symm ▸ hi hz))
    have hsu : (s z).im=0 := by simp [s,u,pow_two,Complex.mul_im,Complex.add_im,hx',hy']
    exact hreal (by simp [a,Complex.sub_im,Complex.add_im,real' hA,hsu])
      (by simp [b',Complex.div_im,real' hB]) (by simp [c,Complex.sub_im,Complex.add_im,real' hC,hsu]) hx' hy'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
