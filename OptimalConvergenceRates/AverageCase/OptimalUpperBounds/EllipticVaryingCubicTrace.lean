import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNonlinearCoordinateInverse
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The two cubic trace components are linear in the cubic row. Their
operator depends analytically on the normalizing frame and is uniformly
Lipschitz in the raw quartic coefficients on a fixed neighborhood. -/

noncomputable section

open Set Metric Filter Finset
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def traceEntry (i : Fin 2) (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ if k=i then ContinuousLinearMap.proj j else 0

def ellipticNormalTraceOperator (s d : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ∑ i : Fin 2, ∑ j : Fin 4,
    ellipticCubicCoordinates s d (Pi.single j 1) ⟨2+i.val,by omega⟩ • traceEntry i j

set_option maxHeartbeats 650000 in
theorem ellipticNormalTraceOperator_apply (s d : ℝ) (r : Fin 4 → ℝ) (i : Fin 2) :
    ellipticNormalTraceOperator s d r i = ellipticCubicCoordinates s d r ⟨2+i.val,by omega⟩ := by
  fin_cases i <;>
    simp [ellipticNormalTraceOperator,ellipticCubicCoordinates,ellipticUnshearCubic,traceEntry,
      Fin.sum_univ_two,Fin.sum_univ_four,Pi.single_apply,smul_eq_mul] <;> ring

theorem ellipticNormalTraceOperator_analyticAt (s d : ℝ) (hd : d≠0) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ellipticNormalTraceOperator p.1 p.2) (s,d) := by
  apply ContDiffAt.analyticAt
  simp only [ellipticNormalTraceOperator,Fin.sum_univ_two,Fin.sum_univ_four]
  simp [ellipticCubicCoordinates,ellipticUnshearCubic,Pi.single_apply]
  fun_prop (disch := simp [hd])

theorem ellipticDecodeRows_trace (q : Fin 5 → ℝ) (r : Fin 12 → ℝ) (i : Fin 2) :
    ellipticDecodeRows q r ⟨7+i.val,by omega⟩ =
      ellipticNormalTraceOperator (q 1) (q 2) (ellipticRawCubic r) i := by
  rw [ellipticNormalTraceOperator_apply]
  fin_cases i <;> rfl

theorem elliptic_varying_cubic_trace {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
      let q₀ := ellipticQuarticChart ellipticRoundParameters
      let F := fun q ↦ ellipticNormalTraceOperator (g q 1) (g q 2)
      g q₀=ellipticRoundParameters ∧ AnalyticOnNhd ℝ g (ball q₀ ε) ∧
      (∀ q ∈ ball q₀ ε, ‖F q-ellipticNormalTraceOperator 0 1‖ ≤ ζ) ∧
      (∀ q ∈ ball q₀ ε, ∀ q' ∈ ball q₀ ε, ‖F q-F q'‖ ≤ K*‖q-q'‖) ∧
      ∀ r : Fin 12 → ℝ, ellipticRawQuartic r ∈ ball q₀ ε →
        1/2 < g (ellipticRawQuartic r) 2 ∧
        AnalyticAt ℝ (fun v ↦ ellipticDecodeRows (g (ellipticRawQuartic v)) v) r ∧
        ellipticNonlinearJetChart (ellipticDecodeRows (g (ellipticRawQuartic r)) r) = r := by
  obtain ⟨δ,hδ,g,hg,ha,hh⟩ := elliptic_nonlinear_coordinate_inverse
  let q₀ := ellipticQuarticChart ellipticRoundParameters
  let F (q : Fin 5 → ℝ) := ellipticNormalTraceOperator (g q 1) (g q 2)
  have han := ha q₀ (mem_ball_self hδ)
  have hc (i : Fin 5) : AnalyticAt ℝ (fun z ↦ g z i) q₀ :=
    ((ContinuousLinearMap.proj i : (Fin 5 → ℝ) →L[ℝ] ℝ).analyticAt _).comp han
  have hd : g q₀ 2≠0 := by rw [show g q₀=ellipticRoundParameters from hg]; norm_num [ellipticRoundParameters]
  have hF : AnalyticAt ℝ F q₀ := (ellipticNormalTraceOperator_analyticAt _ _ hd).comp
    (f:=fun z ↦ (g z 1,g z 2)) ((hc 1).prod (hc 2))
  have hid : F q₀=ellipticNormalTraceOperator 0 1 := by dsimp only [F]; rw [show g q₀=ellipticRoundParameters from hg]; rfl
  have hf₁ : ContDiffAt ℝ 1 F q₀ := hF.contDiffAt
  obtain ⟨L,T,hT,hl⟩ := hf₁.exists_lipschitzOnWith
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds q₀ hδ) (Filter.inter_mem hT
      (hF.continuousAt.preimage_mem_nhds (ball_mem_nhds (F q₀) hζ))))
  refine ⟨ε,max 1 (L:ℝ),hε,le_max_left ..,g,hg,ha.mono (fun _ hx ↦ (hs hx).1),?_,?_,fun r hr ↦ hh r (hs hr).1⟩
  · intro q hq
    have H := mem_ball.mp (hs hq).2.2
    simpa only [dist_eq_norm,hid] using H.le
  · intro q hq q' hq'
    have h := hl.dist_le_mul q (hs hq).2.1 q' (hs hq').2.1
    exact (by simpa only [dist_eq_norm] using h : ‖F q-F q'‖ ≤ (L:ℝ)*‖q-q'‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
