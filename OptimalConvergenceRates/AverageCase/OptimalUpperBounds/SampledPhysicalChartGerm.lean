import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexSoftVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealPolydiskIdentity

/-! The holomorphic germ of the original sampled objective on the soft-hard
product is the projective rational objective evaluated in the physical block
frame. This identifies complex, as well as real, parabolic coefficients. -/

noncomputable section

open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def physicalBlockMap {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) :
    ((Fin 2 → ℂ) × (Fin (1+h) → ℂ)) →L[ℂ] (Fin (3+h) → ℂ) :=
  (complexFrame (coordinateFlagFrame (sampledBlockFrame a δ ha hδ N))).comp (packFlagProduct h).toContinuousLinearMap

theorem physicalBlockMap_real {h : ℕ} {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ) :
    physicalBlockMap ha hδ N (realSlice v,realSlice w)=realSlice (physicalBlockPoint ha hδ N v w) := by
  simp only [physicalBlockMap,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    packFlagProduct_real,complexFrame_real,physicalBlockPoint]

theorem sampled_physical_chart_germ {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) :
    let T := physicalBlockMap ha.ne' hδ.ne' S.N
    let m : ℂ := ((2/(δ^2*a^4):ℝ):ℂ)
    S.f =ᶠ[𝓝 0] fun z ↦ m*centeredChart F (realSlice p+complexFrame U (T z)) := by
  intro T m
  have hd : chartDenominator (realSlice p) ≠ 0 := by
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (chartDenominator_norm_lower _)
    simp [realSlice]
  let α (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := realSlice p+complexFrame U (T z)
  have hc : AnalyticAt ℂ (fun z ↦ m*centeredChart F (α z)) 0 := by
    have H : AnalyticAt ℂ (centeredChart F) (α 0) := by simpa [α] using analyticAt_centeredChart F hd
    exact analyticAt_const.mul (H.comp (analyticAt_const.add (((complexFrame U).analyticAt _).comp (T.analyticAt _))))
  obtain ⟨r,hr,H⟩ := Metric.nhds_basis_ball.mem_iff.mp (S.analytic_objective.eventually_analyticAt.and hc.eventually_analyticAt)
  have he := eqOn_product_of_real hr (fun z hz ↦ (H hz).1) (fun z hz ↦ (H hz).2) (fun v w _ _ ↦ by
    change S.f (realSlice v,realSlice w)=m*centeredChart F (realSlice p+complexFrame U (T (realSlice v,realSlice w)))
    rw [show T (realSlice v,realSlice w)=_ from physicalBlockMap_real ha.ne' hδ.ne' S.N v w,complexFrame_real]
    have hsum (x y : Fin (3+h) → ℝ) : realSlice x+realSlice y=realSlice (x+y) := by ext1 i; simp [realSlice]
    rw [hsum,centeredChart,show projectiveValue F (realSlice (p+U (physicalBlockPoint ha.ne' hδ.ne' S.N v w)))=_ from
      projectiveValue_ofReal F _,S.physical_value]
    dsimp only [m]
    push_cast
    rfl)
  filter_upwards [ball_mem_nhds (0 : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) hr] with z hz
  exact he hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
