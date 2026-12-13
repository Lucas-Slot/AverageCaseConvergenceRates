import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexParentTests
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedTargetBounds

/-! The enlarged analytic parent for the signed sampled objective and its
translation to a real vertex with prescribed normal and weak axes. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexFrameChart (x n e : Fin 2 → ℝ) (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  realSlice x+(z 0) • realSlice n+(z 1) • realSlice e

theorem vertexFrameChart_real (x n e v : Fin 2 → ℝ) :
    vertexFrameChart x n e (realSlice v) = realSlice (x+(v 0) • n+(v 1) • e) := by
  funext i
  simp [vertexFrameChart,realSlice,smul_eq_mul]

theorem vertexFrameChart_norm (x n e : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    ‖vertexFrameChart x n e z‖ ≤ ‖x‖+(‖n‖+‖e‖)*‖z‖ := by
  unfold vertexFrameChart
  grw [norm_add_le,norm_add_le,norm_smul,norm_smul,norm_realSlice_eq,norm_realSlice_eq,
    norm_realSlice_eq,norm_le_pi_norm z 0,norm_le_pi_norm z 1]
  ring_nf <;> exact le_rfl

theorem vertexFrameChart_analytic (x n e : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    AnalyticAt ℂ (vertexFrameChart x n e) z :=
  (analyticAt_const.add (((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).smul
    analyticAt_const)).add (((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).smul analyticAt_const)

def TaylorParent.atVertex (P : TaylorParent 2) (x n e : Fin 2 → ℝ) (L : NNReal)
    (hL : 0 < L) (hspan : ‖x‖+(‖n‖+‖e‖)*(L : ℝ) ≤ P.L) : TaylorParent 2 := by
  let f := P.f ∘ vertexFrameChart x n e
  let K := P.K*(P.L : ℝ)^4/(L : ℝ)^4
  have hL' : 0 < (L : ℝ) := hL
  have hK : 0 ≤ K := div_nonneg (mul_nonneg P.bound_nonneg (by positivity)) (by positivity)
  have heq : K*(L : ℝ)^4=P.K*(P.L : ℝ)^4 := div_mul_cancel₀ _ (pow_ne_zero _ hL'.ne')
  have hin (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ L) : ‖vertexFrameChart x n e z‖ ≤ P.L :=
    (vertexFrameChart_norm ..).trans ((by gcongr : ‖x‖+(‖n‖+‖e‖)*‖z‖ ≤ ‖x‖+(‖n‖+‖e‖)*(L : ℝ)).trans hspan)
  refine ⟨f,L,K,hL,hK,?_,?_,?_⟩
  · intro z hz
    exact (P.family.analytic _ (mem_closedBall_zero_iff.mpr (hin z (mem_closedBall_zero_iff.mp hz)))).comp
      (vertexFrameChart_analytic ..)
  · intro z hz
    rw [heq]
    exact P.family.bound _ (mem_closedBall_zero_iff.mpr (hin z (mem_closedBall_zero_iff.mp hz)))
  · intro v hv
    have hh := hin (realSlice v) ((norm_realSlice_le v).trans hv)
    rw [vertexFrameChart_real,norm_realSlice_eq] at hh
    change 0 ≤ P.f (vertexFrameChart x n e (realSlice v))
    rw [vertexFrameChart_real]
    exact P.family.nonnegative _ hh

theorem TaylorParent.atVertex_tail (P : TaylorParent 2) (x n e : Fin 2 → ℝ) (L : NNReal)
    (hL : 0 < L) (hspan : ‖x‖+(‖n‖+‖e‖)*(L : ℝ) ≤ P.L) :
    let V := P.atVertex x n e L hL hspan
    V.K/(V.L : ℝ)^2 = P.K*(P.L : ℝ)^4/(L : ℝ)^6 := by
  change P.K*(P.L : ℝ)^4/(L : ℝ)^4/(L : ℝ)^2 = _
  ring

def SampledPlanarResidual.signedTaylorParent {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) {r j A : ℝ}
    (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ) (hM : 0 ≤ M) (L : NNReal) (hL : 0 < L)
    (hspan : r/(a*j)*(1+j+|b|)*(L : ℝ) < t) : TaylorParent 2 := by
  let ν := a^4/(A*r^4)
  let s := r/(a*j)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hs : 0 < s := div_pos hr (mul_pos ha hj)
  let T := signedChartFrame hs.ne' hj.ne' b
  let K := ν*M/(L : ℝ)^4
  have hL' : 0 < (L : ℝ) := hL
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hν.le hM) (by positivity)
  have heq : K*(L : ℝ)^4=ν*M := div_mul_cancel₀ _ (pow_ne_zero _ hL'.ne')
  have hin (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ L) : ‖complexFrame T z‖ < t := by
    apply (signedChartFrame_norm hs hj b z).trans_lt
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_lt hspan
  refine ⟨S.signedProfile hr hj A b,L,K,hL,hK,?_,?_,?_⟩
  · intro z hz
    exact analyticAt_const.mul ((S.analytic_section _ (mem_ball_zero_iff.mpr
      (hin z (mem_closedBall_zero_iff.mp hz)))).comp ((complexFrame T).analyticAt _))
  · intro z hz
    change ‖(ν : ℂ)*S.b (complexFrame T z)‖ ≤ _
    rw [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hν.le]
    exact mul_le_mul_of_nonneg_left (S.section_bound _ (mem_ball_zero_iff.mpr
      (hin z (mem_closedBall_zero_iff.mp hz)))) hν.le
  · intro v hv
    have hh := hin (realSlice v) ((norm_realSlice_le v).trans hv)
    rw [complexFrame_real,norm_realSlice_eq] at hh
    change 0 ≤ (ν : ℂ)*S.b (complexFrame T (realSlice v))
    rw [complexFrame_real]
    exact mul_nonneg (Complex.zero_le_real.mpr hν.le) (S.nonnegative _ hh)

theorem signed_vertex_ratio {M a r j A C : ℝ} (ha : 0 < a) (hr : 0 < r) (hj : 0 < j)
    (hA : 0 < A) (hC : 0 < C) :
    let ν := a^4/(A*r^4)
    let L := (C*r/(a*j))⁻¹
    let τ := (r/a)/(Real.sqrt A*j^3)
    ν*M/L^6 = M*C^6*τ^2 := by
  dsimp only
  field_simp <;> ring_nf <;> rw [Real.sq_sqrt hA.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
