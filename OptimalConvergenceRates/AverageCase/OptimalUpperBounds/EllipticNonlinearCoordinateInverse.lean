import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticQuarticCoordinateInverse

/-! Reconstruction of all twelve Gaussian quadratic, cubic and quartic rows
in the varying normal frame. Only the five quartic coefficients determine
the shear and scale. -/

noncomputable section

open Set Metric
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRawQuartic (r : Fin 12 → ℝ) : Fin 5 → ℝ := fun i ↦ r ⟨7+i.val,by omega⟩

def ellipticRawCubic (r : Fin 12 → ℝ) : Fin 4 → ℝ := fun i ↦ r ⟨3+i.val,by omega⟩

/-- Coefficients of the cubic in the frame that undoes the shear and vertical scaling. -/
def ellipticUnshearCubic (s d : ℝ) (r : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![r 0,(r 1-3*s*r 0)/d,(r 2-2*s*r 1+3*s^2*r 0)/d^2,
    (r 3-s*r 2+s^2*r 1-s^3*r 0)/d^3]

def ellipticCubicCoordinates (s d : ℝ) (r : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let v := ellipticUnshearCubic s d r
  ![(v 0-v 2)/4,(v 1-v 3)/4,(3*v 0+v 2)/4,(v 1+3*v 3)/4]

def ellipticDecodeRows (q : Fin 5 → ℝ) (r : Fin 12 → ℝ) : Fin 12 → ℝ :=
  let s := q 1
  let d := q 2
  let v := ellipticCubicCoordinates s d (ellipticRawCubic r)
  let A := r 0
  let B := (r 1-2*s*r 0)/d
  let C := (r 2-s*r 1+s^2*r 0)/d^2
  ![q 0,s,d,q 3,q 4,v 0,v 1,v 2,v 3,(A-C)/2,B/2,(A+C)/2]

set_option maxHeartbeats 800000 in
theorem ellipticDecodeRows_right_inv (q : Fin 5 → ℝ) (r : Fin 12 → ℝ) (hd : q 2 ≠ 0)
    (hq : ellipticQuarticChart q=ellipticRawQuartic r) :
    ellipticNonlinearJetChart (ellipticDecodeRows q r)=r := by
  ext i
  have H (j : Fin 5) := congrFun hq j
  fin_cases i
  all_goals first
    | exact H 0
    | exact H 1
    | exact H 2
    | exact H 3
    | exact H 4
    | simp [ellipticNonlinearJetChart,ellipticJetChart,ellipticDecodeRows,ellipticRawCubic,
        ellipticCubicCoordinates,ellipticUnshearCubic] <;> field_simp [hd] <;> ring

theorem ellipticDecodeRows_analyticAt (q : Fin 5 → ℝ) (r : Fin 12 → ℝ) (hd : q 2 ≠ 0) :
    AnalyticAt ℝ (fun p : (Fin 5 → ℝ) × (Fin 12 → ℝ) ↦ ellipticDecodeRows p.1 p.2) (q,r) := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>
    simp [ellipticDecodeRows,ellipticRawCubic,ellipticCubicCoordinates,ellipticUnshearCubic] <;>
    fun_prop (disch := simp [hd])

theorem elliptic_raw_quartic_analyticAt (r : Fin 12 → ℝ) : AnalyticAt ℝ ellipticRawQuartic r := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (ContinuousLinearMap.proj (⟨7+i.val,by omega⟩ : Fin 12) : (Fin 12 → ℝ) →L[ℝ] ℝ).analyticAt r

/-- A common local inverse works for all lower rows, regardless of their sizes. -/
theorem elliptic_nonlinear_coordinate_inverse :
    ∃ ε > 0, ∃ g : (Fin 5 → ℝ) → Fin 5 → ℝ,
      g (ellipticQuarticChart ellipticRoundParameters) = ellipticRoundParameters ∧
      AnalyticOnNhd ℝ g (ball (ellipticQuarticChart ellipticRoundParameters) ε) ∧
      ∀ r : Fin 12 → ℝ, ellipticRawQuartic r ∈ ball (ellipticQuarticChart ellipticRoundParameters) ε →
        1/2 < g (ellipticRawQuartic r) 2 ∧
        AnalyticAt ℝ (fun v ↦ ellipticDecodeRows (g (ellipticRawQuartic v)) v) r ∧
        ellipticNonlinearJetChart (ellipticDecodeRows (g (ellipticRawQuartic r)) r) = r := by
  obtain ⟨δ,hδ,g,hg,ha,hh⟩ := elliptic_quartic_coordinate_inverse
  let t := ellipticQuarticChart ellipticRoundParameters
  have hga := ha t (mem_ball_self hδ)
  have hc : ContinuousAt (fun z ↦ g z 2) t := (continuous_apply _).continuousAt.comp hga.continuousAt
  have hd : (1/2:ℝ) < g t 2 := by rw [show g t=ellipticRoundParameters from hg]; norm_num [ellipticRoundParameters]
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds t hδ) (hc.eventually_const_lt hd))
  refine ⟨ε,hε,g,hg,ha.mono (fun _ hz ↦ (hs hz).1),?_⟩
  intro r hr
  have hhalf : 1/2 < g (ellipticRawQuartic r) 2 := (hs hr).2
  have hn : g (ellipticRawQuartic r) 2 ≠ 0 := by linarith
  refine ⟨hhalf,?_,ellipticDecodeRows_right_inv _ _ hn (hh _ (hs hr).1)⟩
  exact (ellipticDecodeRows_analyticAt _ _ hn).comp
    (f:=fun v ↦ (g (ellipticRawQuartic v),v))
    (((ha _ (hs hr).1).comp (elliptic_raw_quartic_analyticAt r)).prod analyticAt_id)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
