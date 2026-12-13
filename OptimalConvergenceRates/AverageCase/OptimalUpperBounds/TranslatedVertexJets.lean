import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetResponses
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Cubic and quartic rows of the actual Taylor tensor in a fixed planar
frame. A fifth derivative bound controls both the change of quartic and the
error in the first-order translation of the cubic on the whole disk. -/

noncomputable section
open Set Metric Finset
open scoped ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vertexAxes (e n : E) (k i : ℕ) (u : Fin k) := if u.val < k-i then e else n

def vertexRows {k : ℕ} (e n : E) (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    Fin (k+1) → ℝ := fun i ↦ T (vertexAxes e n k i.val)/(((k-i.val).factorial : ℝ)*i.val.factorial)

def vertexJets (f : E → ℝ) (e n : E) (k : ℕ) (x : E) := vertexRows e n (iteratedFDeriv ℝ k f x)

theorem vertexRows_norm {k : ℕ} {e n : E} (he : ‖e‖ ≤ 1) (hn : ‖n‖ ≤ 1)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) : ‖vertexRows e n T‖ ≤ ‖T‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have hden : 1 ≤ ((k-i.val).factorial : ℝ)*i.val.factorial :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)
  rw [vertexRows,norm_div,Real.norm_of_nonneg (zero_le_one.trans hden)]
  apply (div_le_self (norm_nonneg _) hden).trans
  apply (T.le_opNorm _).trans
  apply mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
  intro j _
  unfold vertexAxes
  split <;> assumption

theorem vertexRows_sub {k : ℕ} (e n : E) (S T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ) :
    vertexRows e n (S-T) = vertexRows e n S-vertexRows e n T := by
  ext i
  simp [vertexRows,sub_div]

theorem vertexJets_lipschitz {k : ℕ} {D : Set E} (hD : Convex ℝ D) {f : E → ℝ}
    (hf : ∀ x ∈ D, AnalyticAt ℝ f x) {M : ℝ} (hb : ∀ z ∈ D, ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ M)
    {e n : E} (he : ‖e‖ ≤ 1) (hn : ‖n‖ ≤ 1) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖vertexJets f e n k x-vertexJets f e n k y‖ ≤ M*‖x-y‖ := by
  unfold vertexJets
  rw [←vertexRows_sub]
  apply (vertexRows_norm he hn _).trans
  exact hD.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hf z hz).contDiffAt.differentiableAt_iteratedFDeriv
    (by simp : (k : WithTop ℕ∞) < ω)) (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hb z hz) hy hx

theorem vertexJets_affine_error {k : ℕ} {P M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) {f : E → ℝ}
    (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (hb : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ (k+1+1) f x‖ ≤ M)
    {e n : E} (he : ‖e‖ ≤ 1) (hn : ‖n‖ ≤ 1) {x y : E}
    (hx : x ∈ closedBall 0 P) (hy : y ∈ closedBall 0 P) :
    ‖vertexJets f e n k x-vertexJets f e n k y-
      vertexRows e n (fderiv ℝ (iteratedFDeriv ℝ k f) 0 (x-y))‖ ≤ M*P*‖x-y‖ := by
  let D := closedBall (0:E) P
  have hdiff (j : ℕ) (x : E) (hx : x ∈ D) : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
    (hf x hx).contDiffAt.differentiableAt_iteratedFDeriv (by simp : (j : WithTop ℕ∞) < ω)
  have hvar (z : E) (hz : z ∈ D) :
      ‖iteratedFDeriv ℝ (k+1) f z-iteratedFDeriv ℝ (k+1) f 0‖ ≤ M*P := by
    have H := (convex_closedBall (0:E) P).norm_image_sub_le_of_norm_fderiv_le (hdiff (k+1))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hb z hz) (mem_closedBall_self hP) hz
    rw [sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hM)
  unfold vertexJets
  rw [←vertexRows_sub,←vertexRows_sub]
  apply (vertexRows_norm he hn _).trans
  apply (convex_closedBall (0:E) P).norm_image_sub_le_of_norm_fderiv_le' (hdiff k) _ hy hx
  intro z hz
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) ℝ
  change ‖L (iteratedFDeriv ℝ (k+1) f z)-L (iteratedFDeriv ℝ (k+1) f 0)‖ ≤ _
  rw [←L.map_sub,L.norm_map]
  exact hvar z hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
