import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealTiltInverse
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartDerivativeBounds

/-! The exact soft-coordinate inverse moves the point by order five.
The constants are uniform on the bounded sampled frames and for all even
degrees at least four. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem tiltError_fifth_bound {n d : ℕ} (hd : 2 ≤ d) (s : Finset (Fin n)) (x : Fin n → ℝ)
    (V : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) {z : Fin n → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hV : ‖V z‖ ≤ K * ‖z‖) (hsmall : (n : ℝ)*K^2*‖z‖^2 ≤ 1/4) :
    ‖tiltError d s x V z‖ ≤ (2*(n : ℝ)*K^2)^2 * ‖z‖^5 := by
  let J := (n : ℝ)*K^2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hs : ∑ i, ‖V z i‖^2 ≤ J*‖z‖^2 := by
    calc _ ≤ ∑ _i : Fin n, (K*‖z‖)^2 := sum_le_sum fun i _ ↦
               pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans hV) 2
         _ = _ := by simp [J]; ring
  have hD : 1/2 ≤ ‖chartDenominator (realSlice x+V z)‖ := by
    apply chartDenominator_norm_lower
    simp only [Pi.add_apply,Complex.add_im,realSlice,ofReal_im,zero_add]
    apply (sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      (sq_abs (V z i).im) ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (V z i)) 2)).trans
    exact hs.trans (hsmall.trans (by norm_num))
  let u := (∑ i, (V z i)^2)/chartDenominator (realSlice x+V z)
  have hu : ‖u‖ ≤ 2*J*‖z‖^2 := by
    dsimp only [u]; rw [norm_div]
    exact (div_le_div₀ (by positivity : 0 ≤ J*‖z‖^2) ((norm_sum_le ..).trans (by simpa only [norm_pow] using hs))
      (by norm_num : (0 : ℝ) < 1/2) hD).trans_eq (by ring)
  have h₁ : ‖u‖ ≤ 1 := by change J*‖z‖^2 ≤ 1/4 at hsmall; linarith
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [tiltError,hi,if_true,norm_neg,norm_mul,norm_pow]
    change ‖z i‖*‖u‖^d ≤ _
    exact (mul_le_mul (norm_le_pi_norm z i) ((pow_le_pow_of_le_one (norm_nonneg _) h₁ hd).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)) (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).trans_eq (by dsimp only [J]; ring)
  · simp [tiltError,hi]; positivity

theorem exact_soft_chart_inverse_order_five_unique (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ) (U : ChartFrame n),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ), ∀ y ∈ ball 0 R,
        ‖I y‖ ≤ 8*‖y‖ ∧ ‖I y-y‖ ≤ C*‖y‖^5 ∧ I y+tiltError d s x (complexFrame U) (I y)=y ∧
        AnalyticAt ℂ I y ∧ (∀ i ∉ s, I y i = y i) ∧ ((∀ i, (y i).im=0) → ∀ i, (I y i).im=0) ∧
          ∀ z ∈ closedBall 0 R, z + tiltError d s x (complexFrame U) z = y → z = I y := by
  obtain ⟨ρ,hρ,H⟩ := exact_soft_chart_inverse n hK
  let B := (n : ℝ)*K
  let J := (n : ℝ)*B^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let R := min (ρ/8) (1/(256*(J+1)))
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hR₁ : R ≤ 1 := (min_le_right ..).trans ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨R,(2*J)^2*8^5,hR,by positivity,?_⟩
  intro d hd s x U hU
  obtain ⟨I,hI⟩ := H d (by omega) s x U hU
  have h0 := hI 0 (mem_ball_self (by positivity))
  have he : I 0 = 0 := (h0.2.2.2.2.2 0 (mem_closedBall_self hρ.le) (by ext i; simp [tiltError])).symm
  refine ⟨I,fun y hy ↦ ?_⟩
  have hy₀ := mem_ball_zero_iff.mp hy
  have hyρ : ‖y‖ < ρ/8 := hy₀.trans_le (min_le_left ..)
  obtain ⟨_,hinv,ha,hh,hr,hu⟩ := hI y (mem_ball_zero_iff.mpr (by linarith))
  have hv := chart_variation (by positivity : 0 < ρ/8) (fun u hu ↦ (hI u hu).2.2.1)
    (fun u hu ↦ (hI u hu).1) (x := 0) (y := y) (mem_ball_self (by linarith))
    (mem_ball_zero_iff.mpr (by linarith))
  rw [he,sub_zero,sub_zero] at hv
  have hIy := hv.trans_eq (show 2*(ρ/2)/(ρ/8)*‖y‖=8*‖y‖ by field_simp <;> ring)
  have hj : J*‖I y‖^2 ≤ 1/4 := by
    have H' := (le_div_iff₀ (by positivity : 0 < 256*(J+1))).mp (hy₀.le.trans (min_le_right ..))
    have hyy : ‖y‖^2 ≤ ‖y‖ := sq_le (norm_nonneg _) (hy₀.le.trans hR₁)
    nlinarith only [H',mul_le_mul_of_nonneg_left hyy hJ,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hIy 2) hJ,norm_nonneg y]
  have hE := tiltError_fifth_bound hd s x (complexFrame U) hB (complexFrame_bound U hU hK (I y)) hj
  have hdiff : I y-y = -tiltError d s x (complexFrame U) (I y) := by
    calc _ = I y-(I y+tiltError d s x (complexFrame U) (I y)) := congrArg (I y-·) hinv.symm
         _ = _ := by abel
  refine ⟨hIy,?_,hinv,ha,hh,hr,fun z hz ↦ hu z ((closedBall_subset_closedBall (by
    calc R ≤ ρ/8 := min_le_left ..
         _ ≤ ρ := by linarith)) hz)⟩
  rw [hdiff,norm_neg]
  exact hE.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hIy 5) (sq_nonneg _)).trans_eq
    (by dsimp only [J,B]; ring))

theorem exact_soft_chart_inverse_order_five (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ) (U : ChartFrame n),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ), ∀ y ∈ ball 0 R,
        ‖I y‖ ≤ 8*‖y‖ ∧ ‖I y-y‖ ≤ C*‖y‖^5 ∧ I y+tiltError d s x (complexFrame U) (I y)=y ∧
        AnalyticAt ℂ I y ∧ (∀ i ∉ s, I y i = y i) ∧ ((∀ i, (y i).im=0) → ∀ i, (I y i).im=0) := by
  obtain ⟨R,C,hR,hC,H⟩ := exact_soft_chart_inverse_order_five_unique n hK
  refine ⟨R,C,hR,hC,?_⟩
  intro d hd s x U hU
  obtain ⟨I,hI⟩ := H d hd s x U hU
  refine ⟨I,fun y hy ↦ ?_⟩
  obtain ⟨hm,he,hinv,ha,hh,hr,_⟩ := hI y hy
  exact ⟨hm,he,hinv,ha,hh,hr⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
