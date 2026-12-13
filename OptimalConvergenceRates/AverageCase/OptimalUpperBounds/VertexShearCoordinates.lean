import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexAffineShear

/-! Composition of the physical Taylor remainders with the affine vertex shear
and rectangular dilation. The mixed error retains its factor of X. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem wienerPow_bound (V : BidiskWiener) (k : ℕ) : ‖wienerPow V k‖ ≤ ‖V‖^k := by
  induction k with
  | zero => simp [wienerPow]
  | succ k ih =>
    rw [wienerPow,pow_succ']
    exact (wienerMul_bound ..).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

def vertexTranslation (s d : ℝ) : BidiskWiener :=
  s • seriesMonomial (0,0)+(4*d) • seriesMonomial (1,0)

def vertexOrdinate (γ s d : ℝ) : BidiskWiener :=
  (4/γ) • seriesMonomial (0,1)-vertexTranslation s d

def vertexSubstitution (T γ s d : ℝ) : WienerPair :=
  ((4/T) • seriesMonomial (1,0),T⁻¹ • vertexOrdinate γ s d)

theorem vertexTranslation_norm (s d : ℝ) : ‖vertexTranslation s d‖ ≤ |s|+4*|d| := by
  exact (norm_add_le ..).trans_eq (by simp [norm_smul,Real.norm_eq_abs,abs_mul])

theorem vertexOrdinate_norm {γ : ℝ} (hγ : 0 < γ) (s d : ℝ) :
    ‖vertexOrdinate γ s d‖ ≤ 4/γ+(|s|+4*|d|) := by
  unfold vertexOrdinate
  apply (norm_sub_le ..).trans
  exact add_le_add (by simp [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4/γ)])
    (vertexTranslation_norm ..)

theorem vertexSubstitution_norm {T γ s d : ℝ} (hT : 4 ≤ T) (hγ : 0 < γ)
    (hy : 4/γ+(|s|+4*|d|) ≤ T) : ‖vertexSubstitution T γ s d‖ ≤ 1 := by
  have ht : 0 < T := by linarith
  apply max_le
  · change ‖(4/T) • seriesMonomial (1,0)‖ ≤ 1
    rw [norm_smul,norm_seriesMonomial,mul_one,Real.norm_of_nonneg (by positivity),div_le_one ht]
    exact hT
  · change ‖T⁻¹ • vertexOrdinate γ s d‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_le_one ht]
    exact (vertexOrdinate_norm hγ ..).trans hy

theorem vertexTranslation_eval (s d : ℝ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (vertexTranslation s d) z = (s : ℂ)+4*d*z.1 := by
  rw [← wienerCharacter_eval _ hz]
  simp [vertexTranslation,map_smul,wienerCharacter,bidiskMonomial,Complex.real_smul]

theorem vertexOrdinate_eval (γ s d : ℝ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (vertexOrdinate γ s d) z = 4*z.2/γ-((s : ℂ)+4*d*z.1) := by
  rw [← wienerCharacter_eval _ hz,vertexOrdinate,map_sub,map_smul,wienerCharacter_eval _ hz (vertexTranslation s d),vertexTranslation_eval _ _ hz]
  simp [wienerCharacter,bidiskMonomial,Complex.real_smul]
  ring

theorem vertexSubstitution_eval (T γ s d : ℝ) (U : BidiskWiener)
    (hZ : ‖vertexSubstitution T γ s d‖ ≤ 1) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerSubst U (vertexSubstitution T γ s d)) z =
      wienerEval U (4*z.1/T,(4*z.2/γ-((s : ℂ)+4*d*z.1))/T) := by
  rw [wienerSubst_eval _ hZ hz]
  apply congrArg (wienerEval U)
  ext1
  · change wienerCharacter z hz ((4/T) • seriesMonomial (1,0)) = _
    simp [map_smul,wienerCharacter,bidiskMonomial,Complex.real_smul]
    ring
  · change wienerCharacter z hz (T⁻¹ • vertexOrdinate γ s d) = _
    rw [map_smul,wienerCharacter_eval,vertexOrdinate_eval _ _ _ hz,Complex.real_smul]
    push_cast
    ring

def vertexTailPullback (a γ T s d : ℝ) (U V : BidiskWiener) : BidiskWiener :=
  let Z := vertexSubstitution T γ s d
  (γ^2*a) • (wienerSubst U Z + (4 : ℝ) • wienerShift (1,0) (wienerSubst V Z))

theorem vertexTailPullback_bounds {a γ T s d : ℝ} (ha : 0 ≤ a)
    (hZ : ‖vertexSubstitution T γ s d‖ ≤ 1) (U V : BidiskWiener) :
    ‖vertexTailPullback a γ T s d U V‖ ≤ γ^2*a*(‖U‖+4*‖V‖) ∧
    ‖wienerVertical (vertexTailPullback a γ T s d U V)‖ ≤ γ^2*a*‖U‖ := by
  have hm : 0 ≤ γ^2*a := by positivity
  let Z := vertexSubstitution T γ s d
  have hV : ‖wienerShift (1,0) (wienerSubst V Z)‖ ≤ ‖V‖ :=
    (((wienerShift (1,0)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (wienerShift_norm _))).trans (wienerSubst_norm _ hZ)
  constructor
  · rw [vertexTailPullback,norm_smul,Real.norm_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    apply (norm_add_le ..).trans
    exact add_le_add (wienerSubst_norm _ hZ) (by rw [norm_smul]; norm_num; linarith only [hV])
  · simp only [vertexTailPullback,map_smul,map_add,wienerVertical_shift,ite_false,one_ne_zero,
      smul_zero,add_zero,norm_smul,Real.norm_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    exact (wienerVertical.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) wienerVertical_norm).trans
      (wienerSubst_norm _ hZ))

theorem vertexTailPullback_eval (a γ T s d : ℝ) (U V : BidiskWiener)
    (hZ : ‖vertexSubstitution T γ s d‖ ≤ 1) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let w : ℂ × ℂ := (4*z.1/T,(4*z.2/γ-((s : ℂ)+4*d*z.1))/T)
    wienerEval (vertexTailPullback a γ T s d U V) z =
      ((γ^2*a : ℝ) : ℂ)*(wienerEval U w+4*z.1*wienerEval V w) := by
  intro w
  rw [← wienerCharacter_eval _ hz,vertexTailPullback,map_smul,map_add,map_smul,
    wienerCharacter_eval,wienerCharacter_eval,wienerEval_shift _ _ hz,
    vertexSubstitution_eval _ _ _ _ _ hZ hz,vertexSubstitution_eval _ _ _ _ _ hZ hz]
  simp [bidiskMonomial,Complex.real_smul,w,mul_assoc] <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
