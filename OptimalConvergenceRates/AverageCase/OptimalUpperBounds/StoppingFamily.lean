import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedStopping
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates

/-! Initial and normalized analytic families for the splitting induction. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure StoppingFamily (n : ℕ) (f : (Fin n → ℂ) → ℂ) (L : NNReal) (K : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall 0 L)
  bound : ∀ z ∈ closedBall 0 L, ‖f z‖ ≤ K*(L:ℝ)^4
  nonnegative : ∀ x : Fin n → ℝ, ‖x‖ ≤ L → 0 ≤ f (fun i ↦ (x i:ℂ))

def translatedChart {n d : ℕ} (G : Form (n+1) (2*d)) (x : Fin n → ℝ) (z : Fin n → ℂ) :=
  centeredChart G (fun i ↦ (x i:ℂ)+z i)

/-- The starting family for every pivot on the Bombieri annulus. Both the
radius and the amplitude are uniform in the raw form and the real center. -/
theorem projective_stopping_family (n d : ℕ) :
    ∃ (L : NNReal) (K : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < K ∧
      ∀ (G : Form (n+1) (2*d)), G.bwNorm ≤ 2 → ∀ x : Fin n → ℝ, ‖x‖ ≤ 1 →
        StoppingFamily n (translatedChart G x) L K := by
  let L : NNReal := ⟨1/(4*((n:ℝ)+1)),by positivity⟩
  let B := Form.coefficientRadiusBound (n+1) (2*d)
  let M := 2*B*(2^(2*d)*2^d+1)
  have hL : 0 < (L:ℝ) := by change 0 < 1/(4*((n:ℝ)+1)); positivity
  have hL₁ : (L:ℝ) ≤ 1 := by
    change 1/(4*((n:ℝ)+1)) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hnL : (n:ℝ)*(L:ℝ) ≤ 1/4 := by
    change (n:ℝ)*(1/(4*((n:ℝ)+1))) ≤ 1/4
    field_simp
    linarith
  have hB := Form.coefficientRadiusBound_pos (n+1) (2*d)
  have hM : 0 < M := by dsimp [M,B]; positivity
  refine ⟨L,M/(L:ℝ)^4,hL,hL₁,by positivity,?_⟩
  intro G hG x hx
  let w (z : Fin n → ℂ) (i : Fin n) := (x i:ℂ)+z i
  have him (z) (hz : z ∈ closedBall 0 L) : ∑ i, ((w z i).im)^2 ≤ 1/2 := by
    have H (i) := (abs_im_le_norm (z i)).trans ((norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz))
    calc _ ≤ ∑ _i : Fin n, (L:ℝ) := by
          apply sum_le_sum; intro i _
          simp only [w,add_im,ofReal_im,zero_add]
          rw [← sq_abs, sq]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((H i).trans hL₁)).trans (H i)
         _ ≤ _ := by simp; linarith
  constructor
  · intro z hz
    have hden := chartDenominator_norm_lower (him z hz)
    have hne := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hden)
    exact (analyticAt_centeredChart G hne).comp (f := w) (analyticAt_const.add analyticAt_id)
  · intro z hz
    have hcoord (i) : ‖w z i‖ ≤ 2 := by
      have hh := (norm_le_pi_norm x i).trans hx
      apply (norm_add_le ..).trans
      rw [Complex.norm_real]
      linarith [(norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)]
    have H := centeredChart_bound G (by norm_num : (1:ℝ) ≤ 2) hcoord (him z hz)
    apply H.trans
    have he : M/(L:ℝ)^4*(L:ℝ)^4 = M := div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hB.le) (by positivity)
  · intro y _
    have he : w (fun i ↦ (y i:ℂ)) = fun i ↦ ((x i+y i:ℝ):ℂ) := by funext i; simp [w]
    change 0 ≤ centeredChart G (w _)
    rw [he,centeredChart,projectiveValue_real,← Complex.ofReal_sub,Complex.zero_le_real]
    exact sub_nonneg.mpr (spherePolyMin_le_eval G.toMvPolynomial _ (chartPoint_mem _))

theorem normalized_nonnegative {n : ℕ} {f : (Fin n → ℂ) → ℂ} {L : NNReal} {K S : ℝ}
    (hf : StoppingFamily n f L K) (hS : 0 ≤ S) (hSL : S ≤ L)
    (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : 0 ≤ normalizedResidual f S (fun i ↦ (x i:ℂ)) := by
  have hx' : ‖S • x‖ ≤ L := by
    rw [norm_smul,Real.norm_of_nonneg hS]
    exact (mul_le_of_le_one_right hS hx).trans hSL
  have he : (S:ℂ) • (fun i ↦ (x i:ℂ)) = fun j ↦ (((S • x) j:ℝ):ℂ) := by
    funext j; simp [smul_eq_mul]
  rw [normalizedResidual,he,Complex.real_smul]
  exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (hf.nonnegative _ hx')

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
