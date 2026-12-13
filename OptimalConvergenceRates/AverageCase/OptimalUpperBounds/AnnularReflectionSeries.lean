import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BlaschkeDivision
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphic corrections for the two boundary circles of a concentric annulus.
Summing successive dilations solves the pair of boundary reflection equations. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem norm_disk_dilate {q R : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ R) : ‖(q : ℂ) * z‖ ≤ R := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq₁).trans hz

/-- Sum the boundary corrections on successive concentric circles. -/
def annularDiskDilationSum (q : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, g ((q : ℂ)^n*z)

theorem annular_disk_dilation_sum {q R : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hzero : g 0 = 0) :
    let P := annularDiskDilationSum q g
    AnalyticOnNhd ℂ P (ball 0 R) ∧ ∀ z : ℂ, ‖z‖ ≤ R → P z = g z + P ((q : ℂ)*z) := by
  intro P
  let c (n : ℕ) := (q : ℂ)^n
  have hc (n : ℕ) : ‖c n‖ = q^n := by simp [c, abs_of_nonneg hq]
  have hscale (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) : ‖c n * z‖ ≤ R := by
    rw [norm_mul, hc]
    exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hq hq₁.le)).trans hz
  have hd : ContinuousOn (dslope g 0) (closedBall 0 R) :=
    fun z hz ↦ (analyticAt_dslope_disk (hg z hz)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hd.norm
  let M := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) : ‖g (c n * z)‖ ≤ q^n * (R*M) := by
    let w := c n * z
    have hw : w ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hscale n z hz)
    have h := sub_smul_dslope_of_zero hzero w
    have hk : ‖dslope g 0 w‖ ≤ M := (hK ⟨w, hw, rfl⟩).trans (le_max_left _ _)
    change ‖g w‖ ≤ _
    rw [← h, sub_zero, norm_smul]
    change ‖c n * z‖ * _ ≤ _
    rw [norm_mul, hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz hk (norm_nonneg _) (hz.trans' (norm_nonneg z)))
      (pow_nonneg hq n)
  have hmajor := (summable_geometric_of_lt_one hq hq₁).mul_right (R*M)
  have hs (z : ℂ) (hz : ‖z‖ ≤ R) : Summable (fun n ↦ g (c n * z)) :=
    Summable.of_norm_bounded hmajor (fun n ↦ hb n z hz)
  constructor
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    apply Complex.differentiableOn_tsum_of_summable_norm hmajor _ isOpen_ball
      (fun n z hz ↦ hb n z (mem_ball_zero_iff.mp hz).le)
    intro n z hz
    exact ((hg _ (mem_closedBall_zero_iff.mpr (hscale n z (mem_ball_zero_iff.mp hz).le))).differentiableAt.comp z
      ((differentiableAt_const (c n)).mul differentiableAt_id)).differentiableWithinAt
  · intro z hz
    simpa [P,annularDiskDilationSum,c,pow_succ,mul_assoc] using (hs z hz).tsum_eq_zero_add

/-- Solve the dilation equation by a normally convergent series. Schwarz
antisymmetry is preserved term by term. -/
private theorem disk_dilation_equation {q R : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hzero : g 0 = 0)
    (hanti : ∀ z : ℂ, ‖z‖ ≤ R → g (conj z) = -conj (g z)) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 R) ∧ ∀ z : ℂ, ‖z‖ ≤ R →
      P z = g z + P ((q : ℂ) * z) ∧ P (conj z) = -conj (P z) := by
  obtain ⟨hP,he⟩ := annular_disk_dilation_sum hq hq₁ hg hzero
  refine ⟨annularDiskDilationSum q g,hP,fun z hz ↦ ⟨he z hz,?_⟩⟩
  simp only [annularDiskDilationSum,Complex.conj_tsum,←tsum_neg]
  apply tsum_congr
  intro n
  have hw : ‖((q^n:ℝ):ℂ)*z‖ ≤ R :=
    norm_disk_dilate (pow_nonneg hq n) (pow_le_one₀ hq hq₁.le) hz
  simpa using hanti (((q^n:ℝ):ℂ)*z) hw

/-- For antisymmetric outer and inner data, find disk functions that simultaneously
correct the two reflected boundary values at the radius ratio `s`. -/
theorem annular_reflection_equations {s R : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1) {o i : ℂ → ℂ}
    (ho : AnalyticOnNhd ℂ o (closedBall 0 R)) (hi : AnalyticOnNhd ℂ i (closedBall 0 R))
    (ho₀ : o 0 = 0) (hi₀ : i 0 = 0)
    (hao : ∀ z : ℂ, ‖z‖ ≤ R → o (conj z) = -conj (o z))
    (hai : ∀ z : ℂ, ‖z‖ ≤ R → i (conj z) = -conj (i z)) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 R) ∧ AnalyticOnNhd ℂ N (ball 0 R) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → P z - N ((s : ℂ)*z) = o z ∧ N z - P ((s : ℂ)*z) = i z ∧
        P (conj z) = -conj (P z) ∧ N (conj z) = -conj (N z) := by
  let g (z : ℂ) := o z + i ((s : ℂ)*z)
  have hsc (z : ℂ) (hz : ‖z‖ ≤ R) := norm_disk_dilate hs hs₁.le hz
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := fun z hz ↦
    (ho z hz).add ((hi _ (mem_closedBall_zero_iff.mpr (hsc z (mem_closedBall_zero_iff.mp hz)))).comp
      (analyticAt_const.mul analyticAt_id))
  have hanti (z : ℂ) (hz : ‖z‖ ≤ R) : g (conj z) = -conj (g z) := by
    dsimp [g]
    rw [hao z hz, ← show conj ((s : ℂ)*z) = s*conj z by simp, hai _ (hsc z hz)]
    simp [add_comm]
  obtain ⟨P, hP, hp⟩ := disk_dilation_equation (sq_nonneg s)
    (show s^2 < 1 by nlinarith [mul_pos (sub_pos.mpr hs₁) (show 0 < 1+s by linarith)])
    hg (by simp [g,ho₀,hi₀]) hanti
  let N (z : ℂ) := i z + P ((s : ℂ)*z)
  refine ⟨P, N, hP, ?_, ?_⟩
  · intro z hz
    have hlt : ‖(s : ℂ)*z‖ < R :=
      (norm_disk_dilate hs hs₁.le (le_refl ‖z‖)).trans_lt (mem_ball_zero_iff.mp hz)
    exact (hi z (ball_subset_closedBall hz)).add ((hP _ (mem_ball_zero_iff.mpr hlt)).comp
      (analyticAt_const.mul analyticAt_id))
  · intro z hz
    have he := (hp z hz).1
    simp only [g, sq, ofReal_mul, mul_assoc] at he
    refine ⟨by dsimp [N]; linear_combination he, by simp [N], (hp z hz).2, ?_⟩
    dsimp [N]
    rw [hai z hz, ← show conj ((s : ℂ)*z) = s*conj z by simp, (hp _ (hsc z hz)).2]
    simp [add_comm]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
