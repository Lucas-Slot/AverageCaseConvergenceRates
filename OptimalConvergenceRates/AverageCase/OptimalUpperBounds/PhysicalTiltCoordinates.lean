import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltDenominator
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NearIdentityCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveCharts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives

/-! A uniformly invertible change to the true soft tilt coordinates in
the scaled hard-Hessian metric. Only the forward displacement norm is used. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def tiltError {n : ℕ} (d : ℕ) (s : Finset (Fin n)) (x : Fin n → ℝ)
    (V : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i ∈ s then -(z i * ((∑ j, (V z j)^2)/chartDenominator (realSlice x+V z))^d) else 0

theorem physical_tilt_error_bounds (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ)
      (V : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), (∀ z, ‖V z‖ ≤ K*‖z‖) →
      AnalyticOnNhd ℂ (tiltError d s x V) (ball 0 R) ∧
      ∀ z ∈ ball 0 R, ‖tiltError d s x V z‖ ≤ M*‖z‖^2 := by
  let J := (n:ℝ)*K^2
  let R := 1/(4*(J+1))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hR' : R ≤ 1 := by dsimp [R]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hJR : J*R ≤ 1/4 := by dsimp [R]; rw [mul_one_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  refine ⟨R,2*J,hR,by positivity,?_⟩
  intro d hd s x V hV
  let N (z : Fin n → ℂ) := ∑ j, (V z j)^2
  let D (z : Fin n → ℂ) := chartDenominator (realSlice x+V z)
  have hc (z : Fin n → ℂ) (i) : ‖V z i‖ ≤ K*‖z‖ := (norm_le_pi_norm _ _).trans (hV z)
  have hsum (z : Fin n → ℂ) : ∑ j, ‖V z j‖^2 ≤ J*‖z‖^2 := by
    calc _ ≤ ∑ _j : Fin n, (K*‖z‖)^2 := sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hc z j) 2
         _ = _ := by simp [J]; ring
  have hN (z : Fin n → ℂ) : ‖N z‖ ≤ J*‖z‖^2 := by
    exact (norm_sum_le ..).trans (by simpa only [norm_pow] using hsum z)
  have hsmall (z : Fin n → ℂ) (hz : z ∈ ball 0 R) : J*‖z‖^2 ≤ 1/4 := by
    have hz' := (mem_ball_zero_iff.mp hz).le
    exact (mul_le_mul_of_nonneg_left ((sq_le (norm_nonneg _) (hz'.trans hR')).trans hz') hJ).trans hJR
  have hD (z : Fin n → ℂ) (hz : z ∈ ball 0 R) : 1/2 ≤ ‖D z‖ := by
    apply chartDenominator_norm_lower
    simp only [Pi.add_apply,Complex.add_im,realSlice,ofReal_im,zero_add]
    apply (sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦
      (sq_abs (V z j).im) ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (V z j)) 2)).trans
    linarith [hsum z,hsmall z hz]
  have hDa (z) : AnalyticAt ℂ D z := by
    let proj (j : Fin n) := (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ)
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j _ ↦
      (analyticAt_const.add ((proj j).analyticAt _ |>.comp (V.analyticAt z))).pow 2)
  have hNa (z) : AnalyticAt ℂ N z := Finset.analyticAt_fun_sum _ fun j _ ↦
    (((ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt _).comp (V.analyticAt z)).pow 2
  constructor
  · intro z hz
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases hi : i ∈ s
    · simp only [tiltError,hi,if_true]
      exact (((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt z).mul
        (((hNa z).div (hDa z) (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hD z hz)))).pow d)).neg
    · simpa only [tiltError,hi,if_false] using (analyticAt_const (𝕜 := ℂ) (v := (0:ℂ)) (x := z))
  · intro z hz
    have hr : ‖N z/D z‖ ≤ 2*(J*‖z‖^2) := by
      rw [norm_div]
      calc _ ≤ (J*‖z‖^2)/(1/2) := div_le_div₀ (by positivity) (hN z) (by norm_num) (hD z hz)
           _ = _ := by ring
    have hr' : ‖N z/D z‖ ≤ 1 := by linarith [hsmall z hz]
    have hpow : ‖N z/D z‖^d ≤ 2*(J*‖z‖^2) :=
      (pow_le_pow_of_le_one (norm_nonneg _) hr' hd).trans (by simpa using hr)
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*J*‖z‖^2)).mpr
    intro i
    by_cases hi : i ∈ s
    · simp only [tiltError,hi,if_true,norm_neg,norm_mul,norm_pow]
      change ‖z i‖*‖N z/D z‖^d ≤ _
      have hz₁ := (norm_le_pi_norm z i).trans ((mem_ball_zero_iff.mp hz).le.trans hR')
      calc _ ≤ ‖N z/D z‖^d := mul_le_of_le_one_left (by positivity) hz₁
           _ ≤ _ := hpow.trans_eq (by ring)
    · simp [tiltError,hi]; positivity

theorem physical_tilt_inverse (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ)
      (V : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), (∀ z, ‖V z‖ ≤ K*‖z‖) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ), ∀ y ∈ ball 0 (r/4),
        ‖I y‖ ≤ r/2 ∧ I y+tiltError d s x V (I y)=y ∧ AnalyticAt ℂ I y ∧
        (∀ i ∉ s, I y i = y i) ∧
        ∀ z ∈ closedBall 0 r, z+tiltError d s x V z=y → z=I y := by
  obtain ⟨R,M,hR,hM,H⟩ := physical_tilt_error_bounds n hK
  obtain ⟨r,hr,_,h⟩ := near_identity_coordinates (n := n) hR hM
  refine ⟨r,hr,?_⟩
  intro d hd s x V hV
  obtain ⟨ha,hb⟩ := H d hd s x V hV
  obtain ⟨I,hI⟩ := h _ ha hb
  refine ⟨I,fun y hy ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hI y hy
  exact ⟨h₁,h₂,h₃,fun i hi ↦ by simpa [tiltError,hi] using congrFun h₂ i,h₄⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
