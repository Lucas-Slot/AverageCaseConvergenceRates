import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic

/-! Derivatives of the objective along an actual hard-stationary graph. One
arbitrary ambient Hessian input is allowed. The cubic identity holds on three
tangent vectors, including for a graph with nonzero curvature. -/

noncomputable section

open Set Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def stationaryEmbedding (g : P → Y) (p : P) := (g p,p)
def stationaryTangent (g : P → Y) (p w : P) := (fderiv ℝ g p w,w)

private theorem tangent_derivative {g : P → Y} {p : P} (hg : DifferentiableAt ℝ g p) (w : P) :
    fderiv ℝ (stationaryEmbedding g) p w = stationaryTangent g p w := by
  have H := hg.hasFDerivAt.prodMk (hasFDerivAt_id p)
  exact congrArg (fun L : P →L[ℝ] Y × P ↦ L w) H.fderiv

private theorem fixed_apply_derivative {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {L : E → A →L[ℝ] B} {x : E} (hL : DifferentiableAt ℝ L x) (a : A) (v : E) :
    fderiv ℝ (fun y ↦ L y a) x v = fderiv ℝ L x v a := by
  have he := ((ContinuousLinearMap.apply ℝ B a).hasFDerivAt.comp x hL.hasFDerivAt).fderiv
  exact congrArg (fun T : E →L[ℝ] B ↦ T v) he

theorem stationary_gradient_row {F : Y × P → ℝ} {g : P → Y} {p : P}
    (hg : DifferentiableAt ℝ g p) (hf : DifferentiableAt ℝ F (stationaryEmbedding g p))
    (hst : ∀ a : Y, fderiv ℝ F (stationaryEmbedding g p) (a,0) = 0) (u : Y × P) :
    fderiv ℝ F (stationaryEmbedding g p) u = fderiv ℝ (F ∘ stationaryEmbedding g) p u.2 := by
  rw [fderiv_comp p hf (hg.prodMk differentiableAt_id), ContinuousLinearMap.comp_apply, tangent_derivative hg]
  have he : u = (u.1-fderiv ℝ g p u.2,0)+stationaryTangent g p u.2 := by
    ext <;> simp [stationaryTangent]
  conv_lhs => rw [he,map_add,hst,zero_add]

variable [CompleteSpace P] [CompleteSpace Y]

theorem stationary_hessian_row {F : Y × P → ℝ} {g : P → Y} {U : Set P} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℝ g U) (hf : ∀ p ∈ U, AnalyticAt ℝ F (stationaryEmbedding g p))
    (hst : ∀ p ∈ U, ∀ a : Y, fderiv ℝ F (stationaryEmbedding g p) (a,0) = 0)
    {p : P} (hp : p ∈ U) (w : P) (u : Y × P) :
    fderiv ℝ (fderiv ℝ F) (stationaryEmbedding g p) (stationaryTangent g p w) u =
      fderiv ℝ (fderiv ℝ (F ∘ stationaryEmbedding g)) p w u.2 := by
  let Z := stationaryEmbedding g
  let b := F ∘ Z
  have hZ : AnalyticAt ℝ Z p := (hg p hp).prod analyticAt_id
  have hb : AnalyticAt ℝ b p := (hf p hp).comp hZ
  have hnear : (fun y ↦ fderiv ℝ F (Z y) u) =ᶠ[𝓝 p] (fun y ↦ fderiv ℝ b y u.2) := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact stationary_gradient_row (hg y hy).differentiableAt (hf y hy).differentiableAt (hst y hy) u
  have H := congrArg (fun L : P →L[ℝ] ℝ ↦ L w) hnear.fderiv_eq
  have hD := (hf p hp).fderiv.differentiableAt
  have hDZ := hD.comp p hZ.differentiableAt
  change fderiv ℝ (fun y ↦ ((fderiv ℝ F) ∘ Z) y u) p w = _ at H
  rw [fixed_apply_derivative hDZ, fderiv_comp p hD hZ.differentiableAt,ContinuousLinearMap.comp_apply,
    show fderiv ℝ Z p w = _ from tangent_derivative (hg p hp).differentiableAt w,
    fixed_apply_derivative hb.fderiv.differentiableAt] at H
  exact H

theorem stationary_cubic_tangent {F : Y × P → ℝ} {g : P → Y} {U : Set P} (hU : IsOpen U)
    (hg : AnalyticOnNhd ℝ g U) (hf : ∀ p ∈ U, AnalyticAt ℝ F (stationaryEmbedding g p))
    (hst : ∀ p ∈ U, ∀ a : Y, fderiv ℝ F (stationaryEmbedding g p) (a,0) = 0)
    {p : P} (hp : p ∈ U) (v w s : P) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (stationaryEmbedding g p) (stationaryTangent g p v)
      (stationaryTangent g p w) (stationaryTangent g p s) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (F ∘ stationaryEmbedding g))) p v w s := by
  let Z := stationaryEmbedding g
  let b := F ∘ Z
  let H := (fderiv ℝ (fderiv ℝ F)) ∘ Z
  let V (y : P) := stationaryTangent g y w
  let u := stationaryTangent g p s
  have hZ : AnalyticAt ℝ Z p := (hg p hp).prod analyticAt_id
  have hb : AnalyticAt ℝ b p := (hf p hp).comp hZ
  have hH₀ := (hf p hp).fderiv.fderiv
  have hH : DifferentiableAt ℝ H p := hH₀.differentiableAt.comp p hZ.differentiableAt
  have hV₁ := ((ContinuousLinearMap.apply ℝ Y w).analyticAt _).comp (hg p hp).fderiv
  have hV : DifferentiableAt ℝ V p := hV₁.differentiableAt.prodMk (differentiableAt_const w)
  have hnear : (fun y ↦ (H y (V y)) u) =ᶠ[𝓝 p] (fun y ↦ fderiv ℝ (fderiv ℝ b) y w s) := by
    filter_upwards [hU.mem_nhds hp] with y hy
    exact stationary_hessian_row hU hg hf hst hy w u
  have he := congrArg (fun L : P →L[ℝ] ℝ ↦ L v) hnear.fderiv_eq
  have hHb : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ b) y w) p :=
    (ContinuousLinearMap.apply ℝ (P →L[ℝ] ℝ) w).differentiableAt.comp p hb.fderiv.fderiv.differentiableAt
  rw [fixed_apply_derivative (hH.clm_apply hV),fderiv_clm_apply hH hV,
    fixed_apply_derivative hHb, fixed_apply_derivative hb.fderiv.fderiv.differentiableAt] at he
  have hVd : (fderiv ℝ V p v).2 = 0 := by
    have H := (hV₁.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) w p)).fderiv
    exact congrArg (fun L : P →L[ℝ] Y × P ↦ (L v).2) H
  have hsnd := (hf p hp).contDiffAt.isSymmSndFDerivAt_of_omega
  have hkill : H p (fderiv ℝ V p v) u = 0 := by
    rw [show H p (fderiv ℝ V p v) u = H p u (fderiv ℝ V p v) from hsnd _ _,
      show H p u (fderiv ℝ V p v) = _ from stationary_hessian_row hU hg hf hst hp s (fderiv ℝ V p v),
      hVd,map_zero]
  change H p (fderiv ℝ V p v) u + fderiv ℝ H p v (V p) u = _ at he
  rw [hkill,zero_add] at he
  change fderiv ℝ ((fderiv ℝ (fderiv ℝ F)) ∘ Z) p v (V p) u = _ at he
  rw [fderiv_comp p hH₀.differentiableAt hZ.differentiableAt,ContinuousLinearMap.comp_apply,
    show fderiv ℝ Z p v = _ from tangent_derivative (hg p hp).differentiableAt v] at he
  exact he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
