import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRotatedJets

/-! A rotated sampled flag carries the same physical form and stopping input.
The smaller physical unit keeps the whole original planar working disk available. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quarticSoftMap_real_norm (i : Fin 5) (x : Fin 2 → ℝ) :
    ‖(1 / 2 : ℝ) • quarticTestRotation i x‖ ≤ ‖x‖ := by
  rw [← norm_realSlice_eq, ← quarticSoftMap_real]
  exact (quarticSoftMap_norm i _).trans (norm_realSlice_le _)

private theorem pack_quarticSplit {h : ℕ} (T : ChartFrame 2)
    (u : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ)) :
    packFlagProduct h (quarticSplitEquiv (1 + h) T u) = contractedFlagMap h T (packFlagProduct h u) :=
  (contractedFlagMap_pack T u.1 u.2).symm

theorem rotated_quartic_pullback {h : ℕ} (T : ChartFrame 2)
    (I : (Fin (3 + h) → ℂ) → (Fin (3 + h) → ℂ)) (f : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ) → ℂ) :
    (fun u ↦ rotatedQuarticObjective T f
      ((packFlagProduct h).symm (rotatedQuarticInverse T I (packFlagProduct h u)))) =
    rotatedQuarticObjective T (fun u ↦ f ((packFlagProduct h).symm (I (packFlagProduct h u)))) := by
  funext u
  unfold rotatedQuarticObjective
  congr 2
  apply (packFlagProduct h).injective
  rw [pack_quarticSplit, (packFlagProduct h).apply_symm_apply, (packFlagProduct h).apply_symm_apply,
    rotatedQuarticInverse, contracted_expandedFlagMap, pack_quarticSplit]

private theorem quarticSplit_real {k : ℕ} (T : ChartFrame 2) (x : Fin 2 → ℝ) (w : Fin k → ℝ) :
    quarticSplitEquiv k T (realSlice x, realSlice w) =
      (realSlice ((1 / 2 : ℝ) • T x), realSlice ((1 / 2 : ℝ) • w)) := by
  refine Prod.ext (quarticSoftMap_real T x) ?_
  change (1 / 2 : ℂ) • realSlice w = realSlice ((1 / 2 : ℝ) • w)
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using realSlice_scale (1 / 2) w

theorem rotated_quartic_real_pullback {h : ℕ} (T : ChartFrame 2)
    (I : (Fin (3 + h) → ℂ) → (Fin (3 + h) → ℂ)) (f : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ) → ℂ)
    (x : Fin 2 → ℝ) (w : Fin (1 + h) → ℝ) :
    flagPullback (rotatedQuarticObjective T f) (rotatedQuarticInverse T I) x w =
      4 * flagPullback f I ((1 / 2 : ℝ) • T x) ((1 / 2 : ℝ) • w) := by
  have he := congrFun (rotated_quartic_pullback T I f) (realSlice x, realSlice w)
  change rotatedQuarticObjective T f _ = 4 * f ((packFlagProduct h).symm
    (I (packFlagProduct h (quarticSplitEquiv (1 + h) T (realSlice x, realSlice w))))) at he
  rw [quarticSplit_real, packFlagProduct_real, packFlagProduct_real] at he
  exact (congrArg Complex.re he).trans (by simp [flagPullback, packFlagReal, Complex.mul_re])

theorem sampled_rotated_quartic (h : ℕ) {c δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (Z : ℝ) :
    ∃ R' > 0, ∀ {d : ℕ}, 2 ≤ d →
    ∀ {a B t H J M Q V : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V), a ≤ 1 →
      ‖frameParameters p U‖ ≤ Z → 0 ≤ J → 0 ≤ M → ∀ i : Fin 5,
      let T := quarticTestRotation i
      ∃ S' : SampledPlanarResidual F p ((softFlagRotation h T).trans U) P a (δ / 2) ha (half_pos hδ)
          c B R' t (2 * H) (2 * J) (4 * M) (4 * Q) (4 * V),
        S'.b = fun z ↦ 4 * S.b (quarticSoftMap T z) := by
  obtain ⟨R', C, hR', hC, HH⟩ := sampled_rotated_quartic_inverse h (c := c) hδ hR Z
  refine ⟨R', hR', ?_⟩
  intro d hd a B t H J M Q V ha p U F P S ha₁ hp hJ hM i T
  let L := quarticSplitEquiv (1 + h) T
  let E := quarticSoftMap T
  let I' := rotatedQuarticInverse T S.I
  let G' (z : Fin 2 → ℂ) := (2 : ℂ) • S.G (E z)
  have he (z) : ‖E z‖ ≤ ‖z‖ := quarticSoftMap_norm i z
  have hem (z : Fin 2 → ℂ) (hz : z ∈ ball 0 t) : E z ∈ ball 0 t :=
    mem_ball_zero_iff.mpr ((he z).trans_lt (mem_ball_zero_iff.mp hz))
  have hl (z : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ)) : ‖L z‖ ≤ ‖z‖ := by
    rw [← norm_packFlagProduct (L z), ← norm_packFlagProduct z, pack_quarticSplit]
    exact (contractedFlagMap_bounds i _).1
  have hlm (z) (hz : z ∈ ball 0 t) : L z ∈ ball 0 t :=
    mem_ball_zero_iff.mpr ((hl z).trans_lt (mem_ball_zero_iff.mp hz))
  have harg (z) : L (z, G' z) = (E z, S.G (E z)) := by
    refine Prod.ext rfl ?_
    change (1 / 2 : ℂ) • ((2 : ℂ) • S.G (E z)) = _
    rw [smul_smul]
    norm_num
  have hnorm (x : ℂ) : ‖4 * x‖ = 4 * ‖x‖ := by rw [norm_mul]; norm_num
  have hre (x : ℂ) : ((4 : ℂ) * x).re = 4 * x.re := by simp [Complex.mul_re]
  obtain ⟨hI, hIa, hIf⟩ := HH hd S ha₁ hp i
  obtain ⟨haF, hF, hg, hh, hm⟩ := S.physical_jets
  let σ := P.r / a
  have hσ : 0 < σ := div_pos P.threshold_pos ha
  have hmix (u : Fin 2 → ℂ) : ‖hardGradientEval _ (1 + h)
      (fderiv ℂ (fderiv ℂ (rotatedQuarticObjective T S.f)) 0 (u, 0))‖ ≤ 4 * M * σ * ‖u‖ := by
    rw [rotated_quartic_mixed T S.analytic_objective]
    apply (hm (complexFrame T u)).trans
    have H' := mul_le_mul_of_nonneg_left (quarticTestRotation_complex_bound i u).1 (mul_nonneg hM hσ.le)
    change M * σ * ‖complexFrame T u‖ ≤ _
    exact H'.trans (by nlinarith only [mul_nonneg (mul_nonneg hM hσ.le) (norm_nonneg u)])
  refine ⟨{
    N := S.N
    hard_bound := S.hard_bound
    I := I'
    f := rotatedQuarticObjective T S.f
    b := fun z ↦ 4 * S.b (E z)
    G := G'
    physical_value := ?_
    inverse := hI
    inverse_flat := ⟨C, hC, hIf⟩
    analytic_objective := ?_
    hessian_bound := (rotated_quartic_hessian T S.analytic_objective) ▸ S.hessian_bound
    physical_jets := ?_
    section_value := ?_
    graph_bound := ?_
    graph_analytic := ?_
    graph_stationary := ?_
    inverse_analytic := hIa
    graph_real := ?_
    analytic_section := ?_
    section_bound := ?_
    nonnegative := ?_
    minimal := ?_
    real_soft_bound := ?_
    small_value := ?_
    lift_factors := fun hc ↦ S.lift_rotated_quartic_factors i hc }, rfl⟩
  · intro v w
    unfold rotatedQuarticObjective
    rw [quarticSplit_real, S.physical_value]
    change 4 * _ = ((2 / ((δ / 2)^2 * a^4) * (affineProjectiveValue F
      (p + U (softFlagRotation h T (physicalBlockPoint ha.ne' _ S.N v w))) - _ ) : ℝ) : ℂ)
    rw [rotated_physicalBlockPoint T ha.ne' hδ.ne' S.N v w]
    push_cast
    ring
  · exact analyticAt_const.mul ((show AnalyticAt ℂ S.f (L 0) by simpa using S.analytic_objective).comp
      (L.toContinuousLinearMap.analyticAt 0))
  · refine ⟨fun z hz ↦ analyticAt_const.mul ((haF _ (hlm z hz)).comp (L.toContinuousLinearMap.analyticAt z)),
      fun z hz ↦ (hnorm _).le.trans (mul_le_mul_of_nonneg_left (hF _ (hlm z hz)) (by norm_num)), ?_, ?_, hmix⟩
    · rw [rotated_quartic_gradient, map_zero, norm_smul, Complex.norm_ofNat]
      change _ ≤ 4 * M * σ^2
      nlinarith only [hg, mul_nonneg hM (sq_nonneg σ)]
    · rw [rotated_quartic_hessian T S.analytic_objective]
      exact hh.trans (min_le_min (by change M * σ ≤ 4 * M * σ; nlinarith only [mul_nonneg hM hσ.le]) le_rfl)
  · intro z
    have hsection := congrFun (rotated_quartic_pullback T S.I S.f) (z, G' z)
    change 4 * S.b (E z) = _
    rw [show _ = 4 * S.f ((packFlagProduct h).symm (S.I (packFlagProduct h (L (z, G' z))))) from hsection, harg,
      S.section_value]
  · intro z hz
    change ‖(2 : ℂ) • S.G (E z)‖ ≤ _
    rw [norm_smul, Complex.norm_ofNat]
    have h := S.graph_bound _ (hem z hz)
    change ‖S.G (E z)‖ ≤ J * (σ + ‖E z‖)^2 at h
    change _ ≤ (2 * J) * (σ + ‖z‖)^2
    have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left (he z) σ) 2) hJ
    linarith only [h, h']
  · intro z hz
    exact (analyticAt_const (v := (2 : ℂ))).smul ((S.graph_analytic _ (hem z hz)).comp (E.analyticAt z))
  · intro z hz
    rw [show (fun u ↦ rotatedQuarticObjective T S.f ((packFlagProduct h).symm (I' (packFlagProduct h u)))) = _
      from rotated_quartic_pullback T S.I S.f, rotated_quartic_gradient]
    change (2 : ℂ) • fiberGradient _ (L (z, G' z)) = 0
    rw [harg, S.graph_stationary _ (hem z hz), smul_zero]
  · intro x hx k
    have h := S.graph_real _ ((quarticSoftMap_real_norm i x).trans_lt hx) k
    change ((2 : ℂ) * S.G (E (realSlice x)) k).im = 0
    rw [show E (realSlice x) = _ from quarticSoftMap_real T x]
    rw [Complex.mul_im, h]
    norm_num
  · intro z hz
    exact analyticAt_const.mul ((S.analytic_section _ (hem z hz)).comp (E.analyticAt z))
  · intro z hz
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (S.section_bound _ (hem z hz)) (by norm_num)
  · intro x hx
    rw [show E (realSlice x) = _ from quarticSoftMap_real T x]
    exact mul_nonneg (by norm_num) (S.nonnegative _ ((quarticSoftMap_real_norm i x).trans_lt hx))
  · intro x hx w hw
    rw [rotated_quartic_real_pullback, hre, show E (realSlice x) = _ from quarticSoftMap_real T x]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
    apply S.minimal _ ((quarticSoftMap_real_norm i x).trans_lt hx)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hw]
  · intro x hx
    change (4 * S.f (L (realSlice x, 0))).re ≤ _
    have hx' : L (realSlice x, 0) = (realSlice ((1 / 2 : ℝ) • T x), 0) := by
      exact Prod.ext (quarticSoftMap_real T x) (by change (1 / 2 : ℂ) • (0 : Fin (1 + h) → ℂ) = 0; simp)
    rw [hre, hx']
    exact (mul_le_mul_of_nonneg_left (S.real_soft_bound _ ((quarticSoftMap_real_norm i x).trans hx))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
  · intro x hx
    rw [hre, show E (realSlice x) = _ from quarticSoftMap_real T x]
    exact (mul_le_mul_of_nonneg_left (S.small_value _ ((quarticSoftMap_real_norm i x).trans hx))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
