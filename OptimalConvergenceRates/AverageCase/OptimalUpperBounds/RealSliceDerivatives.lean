import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Cauchy estimates for the true real tensors of a holomorphic objective on a
physical cap. The real restriction preserves every mixed derivative. -/

noncomputable section

open Set Metric Complex
open scoped ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chart_iteratedFDeriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (k : ℕ) {z : E} (hz : z ∈ ball 0 (R-(k:ℝ)*δ)) :
    ‖iteratedFDeriv ℂ k f z‖ ≤ (2/δ)^k*M := by
  induction k generalizing z with
  | zero => simpa using hb z (by simpa using hz)
  | succ k ih =>
    let U := ball (0:E) (R-(k:ℝ)*δ)
    have hU : U ⊆ ball 0 R := ball_subset_ball (by nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hδ.le])
    have ha (w) (hw : w ∈ U) : AnalyticAt ℂ (iteratedFDeriv ℂ k f) w :=
      (((hf w (hU hw)).contDiffAt (n := ω)).iteratedFDeriv_right (m := ω) (by simp)).analyticAt
    have H := chart_fderiv_bound hδ ha (fun w hw ↦ ih hw) (z := z) (by
      convert hz using 2 <;> push_cast <;> ring)
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact H.trans_eq (by rw [pow_succ]; ring)

def realSliceMap (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem realSlice_tensor {n k : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (x : Fin n → ℝ) (hx : realSlice x ∈ U)
    (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun y ↦ (f (realSlice y)).re) x v =
      (iteratedFDeriv ℂ k f (realSlice x) (fun j ↦ realSlice (v j))).re := by
  let L := realSliceMap n
  let W := L ⁻¹' U
  have hW : IsOpen W := hU.preimage L.continuous
  have hfr : ContDiffOn ℝ k f U := fun w hw ↦
    ((hf w hw).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hcomp := L.iteratedFDerivWithin_comp_right hfr hU.uniqueDiffOn hW.uniqueDiffOn
    (x := x) (show L x ∈ U from hx) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hW (show x ∈ W from hx),iteratedFDerivWithin_of_isOpen k hU (show L x ∈ U from hx)] at hcomp
  have hfa : ContDiffAt ℂ k f (L x) := (hf _ hx).contDiffAt
  have he := hfa.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  change iteratedFDeriv ℝ k (reCLM ∘ (f ∘ L)) x v = _
  have hfr' : ContDiffAt ℝ k f (L x) := ((hf (L x) hx).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hfc : ContDiffAt ℝ k (f ∘ L) x := hfr'.comp x L.contDiff.contDiffAt
  rw [reCLM.iteratedFDeriv_comp_left hfc (i := k) le_rfl,hcomp,← he]
  rfl

theorem realSlice_tensor_bound {n k : ℕ} {f : (Fin n → ℂ) → ℂ} {R δ M : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    {x : Fin n → ℝ} (hx : ‖x‖ < R-(k:ℝ)*δ) (v : Fin k → Fin n → ℝ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ k (fun y ↦ (f (realSlice y)).re) x v| ≤ (2/δ)^k*M := by
  have hx' : realSlice x ∈ ball 0 (R-(k:ℝ)*δ) :=
    mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt hx)
  have hxR := (ball_subset_ball (by nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hδ.le] :
    R-(k:ℝ)*δ ≤ R)) hx'
  rw [realSlice_tensor isOpen_ball hf x hxR]
  apply (abs_re_le_norm _).trans
  apply ((iteratedFDeriv ℂ k f (realSlice x)).le_opNorm _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (chart_iteratedFDeriv_bound hδ hf hb k hx')
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (norm_realSlice_le _).trans (hv i)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
