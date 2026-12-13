import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexShearedErrorBounds

/-! Identification of both local test profiles with one rectangular rescaling of
the actual nonnegative vertex objective. The retained pencil uses the original
longitudinal quadratic coefficient. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_shifted_ordinate_bound {x y γ s d T : ℝ} (hγ : 0 < γ) (hx : |x| ≤ 4) (hy : |y| ≤ 4)
    (hrect : 4/γ+(|s|+4*|d|) ≤ T) : |y/γ-(s+d*x)| ≤ T := by
  apply (abs_sub _ _).trans
  apply le_trans _ hrect
  apply add_le_add
  · rw [abs_div,abs_of_pos hγ]; exact div_le_div_of_nonneg_right hy hγ.le
  · apply (abs_add_le s (d*x)).trans
    rw [abs_mul,mul_comm 4]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

theorem vertex_physical_shear (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {a γ T : ℝ} (ha : a*vertexJetCoeff p 2 2=1)
    (hγ : 0 < γ) (hT : 4 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (hrect : 4/γ+(|vertexShearOffset a (vertexJetCoeff p)|+4*|vertexShearSlope a (vertexJetCoeff p)|) ≤ T)
    (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    let c := vertexJetCoeff p
    let u := y/γ-vertexShearValue a c x
    let R := shearedHorizontalSeries a γ c
    let U := vertexSixthRemainder p T
    let V := vertexMixedSeries c T
    let f := ((γ^2*a : ℝ) : ℂ)*P.f (realSlice ![x,u])
    vertexRemainderProfile (γ*vertexNeck a c) 0 R (vertexContactError a γ T c U V) x y = f ∧
    vertexRemainderProfile 0 (a*c 0 2) R (vertexTransverseError a γ T c U V) x y = f := by
  intro c u R U V f
  let s := vertexShearOffset a c
  let d := vertexShearSlope a c
  let Y := vertexOrdinate γ s d
  let z : ℂ × ℂ := ((x : ℂ)/4,(y : ℂ)/4)
  let w : ℂ × ℂ := ((x : ℂ)/T,(u : ℂ)/T)
  let D := vertexTailPullback a γ T s d U V
  have ht : 0 < T := by linarith
  have hz : ‖z‖ ≤ 1 := by
    apply max_le <;> change ‖(_ : ℂ)/4‖ ≤ 1 <;> rw [norm_div,Complex.norm_real,Real.norm_eq_abs] <;> norm_num <;> linarith
  have hZ := vertexSubstitution_norm hT hγ hrect
  have hu : |u| ≤ T := vertex_shifted_ordinate_bound hγ hx hy hrect
  have hS : wienerEval (vertexTranslation s d) z = ((vertexShearValue a c x : ℝ) : ℂ) := by
    rw [vertexTranslation_eval _ _ hz]
    dsimp only [z,s,d,vertexShearValue]
    push_cast
    ring
  have hY : wienerEval Y z = (u : ℂ) := by
    rw [show Y=vertexOrdinate γ s d from rfl,vertexOrdinate_eval _ _ _ hz]
    dsimp only [z,u,s,d,vertexShearValue]
    push_cast
    ring
  have hW : wienerEval (vertexWeakResidual c Y) z = ((vertexWeakValue c u-c 0 2*u^2 : ℝ) : ℂ) := by
    rw [vertexWeakResidual_eval _ _ hz]
    try dsimp only
    rw [hY]
    unfold vertexWeakValue
    push_cast
    ring
  have hD : wienerEval D z = ((γ^2*a : ℝ) : ℂ)*(wienerEval U w+(x : ℂ)*wienerEval V w) := by
    rw [show D=vertexTailPullback a γ T s d U V from rfl,vertexTailPullback_eval _ _ _ _ _ _ _ hZ hz]
    have hw : (4*z.1/T,(4*z.2/γ-((s : ℂ)+4*d*z.1))/T) = w := by
      ext1 <;> dsimp [z,w,u,s,d,vertexShearValue] <;> push_cast <;> ring
    try dsimp only
    rw [hw,show 4*z.1=(x : ℂ) by dsimp [z]; ring]
  have hE : wienerEval (vertexContactError a γ T c U V) z =
      ((γ^2*a : ℝ) : ℂ)*((vertexWeakValue c u : ℝ) : ℂ)+wienerEval D z := by
    change wienerCharacter z hz ((γ^2*a) • (vertexWeakResidual c Y+c 0 2 • wienerPow Y 2)+D) = _
    rw [map_add,map_smul,map_add,map_smul]
    simp only [wienerCharacter_eval,Complex.real_smul,wienerPow_eval _ hz,hW,hY]
    push_cast
    ring
  have hF : wienerEval (vertexTransverseError a γ T c U V) z =
      ((γ^2*a : ℝ) : ℂ)*((vertexWeakValue c u : ℝ) : ℂ)-(a*c 0 2 : ℝ)*((y : ℂ)^2)+
        2*((γ*vertexNeck a c : ℝ) : ℂ)*x*y+wienerEval D z := by
    change wienerCharacter z hz ((γ^2*a) • vertexWeakResidual c Y+
      vertexQuadraticCross (a*c 0 2) γ s d+(32*γ*vertexNeck a c) • seriesMonomial (1,1)+D) = _
    simp only [map_add,map_smul,Complex.real_smul]
    have hxy : wienerCharacter z hz (seriesMonomial (1,1)) = z.1*z.2 := by simp [wienerCharacter,bidiskMonomial]
    rw [hxy]
    simp only [wienerCharacter_eval,hW,vertexQuadraticCross_eval _ _ _ _ hz,hS]
    dsimp only [u,z]
    push_cast
    field_simp [show (γ : ℂ) ≠ 0 by exact_mod_cast hγ.ne'] <;> ring
  have hcore := vertex_raw_shear a c ha hγ x y
  change γ^2*a*vertexRawCore c x u = x^2*y^2+2*(γ*vertexNeck a c)*x*y+(horizontalQuartic R).eval x at hcore
  have H := vertex_frame_expansion P hp ht hTL x u (hx.trans hT) hu
  change P.f (realSlice ![x,u]) = ((vertexRawCore c x u+vertexWeakValue c u : ℝ) : ℂ)+
    wienerEval U w+(x : ℂ)*wienerEval V w at H
  have hcore' := congrArg Complex.ofReal hcore
  push_cast at hcore'
  change _ = ((γ^2*a : ℝ) : ℂ)*P.f (realSlice ![x,u]) ∧ _ = ((γ^2*a : ℝ) : ℂ)*P.f (realSlice ![x,u])
  simp only [vertexRemainderProfile,intervalPolyValue_real,H,Complex.ofReal_zero,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
  constructor
  · rw [hE,hD]
    push_cast
    linear_combination -hcore'
  · rw [hF,hD]
    push_cast
    linear_combination -hcore'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
