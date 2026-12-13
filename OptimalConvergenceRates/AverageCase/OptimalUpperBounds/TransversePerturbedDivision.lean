import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseDivisionBounds

/-! Division for the actual perturbed transverse pencil. The normal
velocity has a smaller axis norm, so its horizontal derivative only
needs a bulk bound of order t. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseColumnError (V : TransverseDivision) (Ex Ey : BidiskWiener) :
    BidiskWiener →L[ℝ] BidiskWiener :=
  V.defect + (wienerMul Ex).comp V.x + (wienerMul Ey).comp V.y

private theorem transverse_product_weight {t : ℝ} (ht : 0 < t) (f g : BidiskWiener) :
    vertexWeight t (wienerMul f g) ≤
      ‖f‖*‖g‖ + ‖wienerVertical f‖*‖wienerVertical g‖/t := by
  rw [vertexWeight,wienerVertical_mul]
  exact add_le_add (wienerMul_bound ..) (div_le_div_of_nonneg_right (wienerMul_bound ..) ht.le)

theorem transverse_column_small {t K ε η c₀ c₁ : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2)
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 ≤ η)
    (hc₀ : |c₀| ≤ ε*t) (hc₁ : |c₁| ≤ ε) (D Ex Ey : BidiskWiener) (hD : ‖D‖ ≤ K)
    (hx : ‖Ex‖ ≤ η*t) (hy : ‖Ey‖ ≤ η*t) (hvy : ‖wienerVertical Ey‖ ≤ η*t^2)
    (hsmall : 15*ε+(7+26*K)*η ≤ 1/8) (f : BidiskWiener) :
    let V := transverseDivision t c₀ c₁ D
    vertexWeight t (transverseColumnError V Ex Ey f) ≤ vertexWeight t f/8 := by
  intro V
  let B := vertexWeight t f
  have hB := vertexWeight_nonneg ht.le f
  obtain ⟨hX,hX₀,hY,_,hZ⟩ := transverse_division_bounds ht ht₂ hK hε hε' hc₀ hc₁ D f hD
  change ‖V.x f‖ ≤ 5*B/t at hX
  change ‖wienerVertical (V.x f)‖ ≤ 2*B at hX₀
  change ‖V.y f‖ ≤ 13*K*B/t at hY
  change vertexWeight t (V.defect f) ≤ 15*ε*B at hZ
  have hv (u : BidiskWiener) : ‖wienerVertical u‖ ≤ ‖u‖ :=
    (wienerVertical.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm)
  have x : vertexWeight t (wienerMul Ex (V.x f)) ≤ 7*η*B := by
    apply (transverse_product_weight ht ..).trans
    apply (add_le_add (mul_le_mul hx hX (norm_nonneg _) (mul_nonneg hη ht.le))
      (div_le_div_of_nonneg_right
        (mul_le_mul ((hv _).trans hx) hX₀ (norm_nonneg _) (mul_nonneg hη ht.le)) ht.le)).trans_eq
    field_simp
    <;> ring
  have y : vertexWeight t (wienerMul Ey (V.y f)) ≤ 26*K*η*B := by
    apply (transverse_product_weight ht ..).trans
    apply (add_le_add (mul_le_mul hy hY (norm_nonneg _) (mul_nonneg hη ht.le))
      (div_le_div_of_nonneg_right
        (mul_le_mul hvy ((hv _).trans hY) (norm_nonneg _) (mul_nonneg hη (sq_nonneg t))) ht.le)).trans_eq
    field_simp
    <;> ring
  change vertexWeight t (V.defect f+wienerMul Ex (V.x f)+wienerMul Ey (V.y f)) ≤ B/8
  apply (vertexWeight_add ht.le ..).trans
  apply (add_le_add ((vertexWeight_add ht.le ..).trans (add_le_add hZ x)) y).trans
  linear_combination mul_le_mul_of_nonneg_right hsmall hB

structure TransverseVelocity where
  x : BidiskWiener
  y : BidiskWiener
  low : BidiskWiener

def transverseVelocity (t c₀ c₁ : ℝ) (D Ex Ey f : BidiskWiener) : TransverseVelocity :=
  let V := transverseDivision t c₀ c₁ D
  let g := vertexNeumann t (transverseColumnError V Ex Ey) f
  ⟨V.x g,V.y g,V.low g⟩

theorem transverse_perturbed_division {t K ε η c₀ c₁ : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2)
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hη : 0 ≤ η)
    (hc₀ : |c₀| ≤ ε*t) (hc₁ : |c₁| ≤ ε) (D Ex Ey f : BidiskWiener) (hD : ‖D‖ ≤ K)
    (hx : ‖Ex‖ ≤ η*t) (hy : ‖Ey‖ ≤ η*t) (hvy : ‖wienerVertical Ey‖ ≤ η*t^2)
    (hsmall : 15*ε+(7+26*K)*η ≤ 1/8) :
    let V := transverseVelocity t c₀ c₁ D Ex Ey f
    let B := vertexWeight t f
    wienerMul (transverseHorizontalColumn t c₀ c₁ D+Ex) V.x +
      wienerMul (transverseVerticalColumn t+Ey) V.y + V.low = f ∧
    transverseLow V.low = V.low ∧ ‖V.x‖ ≤ 30*B/t ∧
    ‖wienerVertical V.x‖ ≤ 12*B ∧ ‖V.y‖ ≤ 78*K*B/t ∧ vertexWeight t V.low ≤ 30*B := by
  intro V B
  let W := transverseDivision t c₀ c₁ D
  let g := vertexNeumann t (transverseColumnError W Ex Ey) f
  have ht' : t ≤ 1 := by nlinarith only [ht₂,sq_nonneg (t-1)]
  obtain ⟨hg,hw⟩ := vertex_neumann_inverse ht ht' (transverseColumnError W Ex Ey)
    (transverse_column_small ht ht₂ hK hε hε' hη hc₀ hc₁ D Ex Ey hD hx hy hvy hsmall) f
  change g+transverseColumnError W Ex Ey g = f at hg
  change vertexWeight t g ≤ 6*B at hw
  obtain ⟨hX,hX₀,hY,hL,_⟩ := transverse_division_bounds ht ht₂ hK hε hε' hc₀ hc₁ D g hD
  have he := transverse_division_identity ht ht₂ c₀ c₁ D g
  refine ⟨?_,transverseLow_retract _,?_,?_,?_,?_⟩
  · rw [← hg]
    change wienerMul (_+Ex) (W.x g)+wienerMul (_+Ey) (W.y g)+W.low g =
      g+(W.defect g+wienerMul Ex (W.x g)+wienerMul Ey (W.y g))
    simp only [map_add,ContinuousLinearMap.add_apply]
    linear_combination (norm := abel) he
  · exact hX.trans (div_le_div_of_nonneg_right (by linarith only [hw]) ht.le)
  · exact hX₀.trans (by linarith only [hw])
  · apply hY.trans
    exact div_le_div_of_nonneg_right (by
      linear_combination 13 * mul_le_mul_of_nonneg_left hw (zero_le_one.trans hK)) ht.le
  · exact hL.trans (by linarith only [hw])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
