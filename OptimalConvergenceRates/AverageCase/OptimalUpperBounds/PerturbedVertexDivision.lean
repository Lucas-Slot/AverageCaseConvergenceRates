import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexWeightedInverse

/-! Division for the vertex pencil with a mixed scalar and a spatially
dependent perturbation. Only the pure vertical perturbation of the contact
and transverse columns needs the smaller axis budget. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertexWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (f : BidiskWiener) : 0 ≤ vertexWeight t f :=
  add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) ht)

theorem vertexWeight_add {t : ℝ} (ht : 0 ≤ t) (f g : BidiskWiener) :
    vertexWeight t (f+g) ≤ vertexWeight t f + vertexWeight t g := by
  simp only [vertexWeight,map_add]
  have hh := div_le_div_of_nonneg_right (norm_add_le (wienerVertical f) (wienerVertical g)) ht
  rw [add_div] at hh
  linarith only [norm_add_le f g,hh]

theorem vertexWeight_mul {t : ℝ} (ht : 0 ≤ t) (f g : BidiskWiener) :
    vertexWeight t (wienerMul f g) ≤ vertexWeight t f * ‖g‖ := by
  have hg := (wienerVertical.le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  have he := (wienerMul_bound (wienerVertical f) (wienerVertical g)).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
  simp only [vertexWeight,wienerVertical_mul,add_mul,div_mul_eq_mul_div]
  exact add_le_add (wienerMul_bound _ _) (div_le_div_of_nonneg_right he ht)

/-- Error in the three columns of the unperturbed contact inverse. -/
def vertexColumnChange (D : VertexDivision) (eS eT eU : BidiskWiener) :
    BidiskWiener →L[ℝ] BidiskWiener :=
  (wienerMul eS).comp D.multiplier + (wienerMul eT).comp D.slide +
    (wienerMul eU).comp D.transverse

theorem vertexColumnChange_small {t l c K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hc : |c| ≤ 1/2) (hl : |l| ≤ K*t) (S T : BidiskWiener) (hnS : ‖S‖ ≤ K)
    (hnT : ‖T‖ ≤ K) (eS eT eU : BidiskWiener)
    (hsmall : 3*K*vertexWeight t eS + 2*t*vertexWeight t eT + 12*K^2*vertexWeight t eU ≤ t/8)
    (z : BidiskWiener) :
    let D := vertexBaseDivision t l c S T
    vertexWeight t (vertexColumnChange D eS eT eU z) ≤ vertexWeight t z/8 := by
  intro D
  obtain ⟨hv,_,_,ha,hw,_⟩ := vertex_base_bounds ht ht' hK hc hl S T hnS hnT z
  let Z := vertexWeight t z
  have hZ := vertexWeight_nonneg ht.le z
  have ha' := (vertexWeight_mul ht.le eS (D.multiplier z)).trans
    (mul_le_mul_of_nonneg_left ha (vertexWeight_nonneg ht.le eS))
  have hv' := (vertexWeight_mul ht.le eT (D.slide z)).trans
    (mul_le_mul_of_nonneg_left hv (vertexWeight_nonneg ht.le eT))
  have hw' := (vertexWeight_mul ht.le eU (D.transverse z)).trans
    (mul_le_mul_of_nonneg_left hw (vertexWeight_nonneg ht.le eU))
  have h := (vertexWeight_add ht.le
    (wienerMul eS (D.multiplier z)+wienerMul eT (D.slide z)) (wienerMul eU (D.transverse z))).trans
    (add_le_add ((vertexWeight_add ht.le _ _).trans (add_le_add ha' hv')) hw')
  apply h.trans
  change vertexWeight t eS*(3*K*Z/t)+vertexWeight t eT*(2*Z)+
    vertexWeight t eU*(12*K^2*Z/t) ≤ Z/8
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  have hz := mul_le_mul_of_nonneg_right hsmall (div_nonneg hZ ht.le)
  change _ ≤ t/8*(Z/t) at hz
  field_simp [ht.ne'] at hz ⊢
  linarith only [hz]

theorem perturbed_vertex_division {t l c K : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hK : 1 ≤ K)
    (hc : |c| ≤ 1/2) (hl : |l| ≤ K*t)
    (S T : BidiskWiener) (hS : wienerVertical S = t^2 • seriesMonomial (0,0))
    (hS' : wienerRow 1 S = 0) (hT : wienerVertical T = l • seriesMonomial (0,0))
    (hT' : wienerRow 1 T = seriesMonomial (0,2) + c • seriesMonomial (0,0))
    (hnS : ‖S‖ ≤ K) (hnT : ‖T‖ ≤ K) (eS eT eU : BidiskWiener)
    (hsmall : 3*K*vertexWeight t eS + 2*t*vertexWeight t eT + 12*K^2*vertexWeight t eU ≤ t/8)
    (f : BidiskWiener) :
    let D := vertexBaseDivision t l c S T
    let g := vertexNeumann t (vertexColumnChange D eS eT eU) f
    let A := D.multiplier g
    let V := D.slide g
    let W := D.transverse g
    let P := D.pure g
    let d := D.mixed g
    let B := vertexWeight t f
    wienerMul (S+eS) A + wienerMul (T+eT) V +
      wienerMul (seriesMonomial (2,1)+eU) W + P + d • seriesMonomial (1,1) = f ∧
    wienerLine P = P ∧ wienerVertical P = 0 ∧
    ‖wienerRow 1 P‖ ≤ 12*B ∧ |d| ≤ 12*B ∧ ‖V‖ ≤ 12*B ∧
    ‖A‖ ≤ 18*K*B/t ∧ ‖W‖ ≤ 72*K^2*B/t ∧ ‖P‖ ≤ 72*K^2*B/t ∧
    wienerVertical V = V ∧ wienerVertical A = A := by
  intro D g A V W P d B
  have hchange := vertexColumnChange_small ht ht' hK hc hl S T hnS hnT eS eT eU hsmall
  obtain ⟨hsolve,hg⟩ := vertex_neumann_inverse ht ht' (vertexColumnChange D eS eT eU) hchange f
  change vertexWeight t g ≤ 6*B at hg
  obtain ⟨hh,hp,hp₀,hp₁,hv₀,ha₀⟩ := vertex_base_division ht hc S T hS hS' hT hT' g
  obtain ⟨hv,hd,hu,ha,hw,hp'⟩ := vertex_base_bounds ht ht' hK hc hl S T hnS hnT g
  have hs₁ : 3*K*vertexWeight t g/t ≤ 18*K*B/t := by
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ K by linarith)]
  have hs₂ : 12*K^2*vertexWeight t g/t ≤ 72*K^2*B/t := by
    apply div_le_div_of_nonneg_right _ ht.le
    nlinarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg K)]
  refine ⟨?_,hp,hp₀,?_,by linarith only [hd,hg],by linarith only [hv,hg],ha.trans hs₁,
    hw.trans hs₂,hp'.trans hs₂,hv₀,ha₀⟩
  · simp only [map_add,ContinuousLinearMap.add_apply,wienerMul_monomial]
    change wienerMul S A + wienerMul T V + wienerShift (2,1) W + P +
      d • seriesMonomial (1,1) = g at hh
    change g + (wienerMul eS A + wienerMul eT V + wienerMul eU W) = f at hsolve
    linear_combination (norm := abel) hh + hsolve
  · change wienerRow 1 P = _ at hp₁
    rw [hp₁,norm_smul,norm_seriesMonomial,mul_one,Real.norm_eq_abs]
    linarith only [hu,hg]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
