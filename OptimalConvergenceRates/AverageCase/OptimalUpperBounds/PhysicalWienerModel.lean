import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticJet

/-! Equality of the normalized Wiener model with the physical objective
on the entire real unit bidisk, including positivity. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def principalWienerRow (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) :=
  homogeneousWiener 4 (realBinaryRow p 4)

def physicalWienerModel (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (z : ℂ × ℂ) : ℂ :=
  perturbedQuarticValue (wienerQuartic (principalWienerRow p)) (smallTaylorPart p T).1 z +
    wienerEval (tailTaylorPart p T).1 z

theorem physicalWienerModel_value (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) :
    (T:ℂ)^4 * physicalWienerModel p T (x 0,x 1) = P.f ((T:ℂ) • realSlice x) := by
  let z : ℂ × ℂ := (x 0,x 1)
  have hz : ‖z‖ ≤ 1 := max_le (by simpa [z] using (norm_le_pi_norm x 0).trans hx)
    (by simpa [z] using (norm_le_pi_norm x 1).trans hx)
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have htL : T ≤ P.L := by have := (div_le_iff₀ hL).mp hTL; linarith
  have hn : ‖T • x‖ ≤ P.L := by
    rw [norm_smul,Real.norm_of_nonneg hT.le]
    exact (mul_le_of_le_one_right hT.le hx).trans htL
  have hp₀ := P.family.nonnegative (T • x) hn
  have hv : (fun i ↦ (((T • x) i:ℝ):ℂ))=(T:ℂ) • realSlice x := by ext i; simp [realSlice]
  rw [hv] at hp₀
  have hreal : ((P.f ((T:ℂ) • realSlice x)).re:ℂ) = P.f ((T:ℂ) • realSlice x) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hp₀).2
  have hq : wienerLow (principalWienerRow p)=principalWienerRow p :=
    homogeneousWiener_low le_rfl _ (binaryRow_degree _)
  have h4 : (scaledTaylorTerm p T 4).1=principalWienerRow p := by
    simp [scaledTaylorTerm,principalWienerRow,hT.ne']
  have hh := real_taylor_reconstruction P hp hT hTL x hx
  change wienerEval (smallTaylorPart p T).1 z + wienerEval (scaledTaylorTerm p T 4).1 z +
    wienerEval (tailTaylorPart p T).1 z = _ at hh
  rw [h4,hreal] at hh
  change (T:ℂ)^4 * (perturbedQuarticValue _ _ z+wienerEval _ z)=_
  rw [perturbedQuarticValue,wienerQuarticValue_eval,← wienerLow_eval _ hz,← wienerLow_eval _ hz,
    hq,smallTaylorPart_low,add_comm (wienerEval (principalWienerRow p) z),hh,Complex.real_smul]
  push_cast
  field_simp [show (T:ℂ) ≠ 0 by exact_mod_cast hT.ne'] <;> ring

theorem physicalWienerModel_nonnegative (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (a b : ℝ) (hz : ‖((a:ℂ),(b:ℂ))‖ ≤ 1) :
    0 ≤ (physicalWienerModel p T ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re := by
  let x : Fin 2 → ℝ := ![(1/2)*a,(1/2)*b]
  have hx : ‖x‖ ≤ 1 := by
    have ha := (le_max_left .. : ‖(a:ℂ)‖ ≤ ‖((a:ℂ),(b:ℂ))‖).trans hz
    have hb := (le_max_right .. : ‖(b:ℂ)‖ ≤ ‖((a:ℂ),(b:ℂ))‖).trans hz
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp [x,norm_mul] at * <;> linarith
  have he : (1/2:ℝ) • ((a:ℂ),(b:ℂ)) = ((x 0:ℂ),(x 1:ℂ)) := by ext1 <;> simp [x,Complex.real_smul]
  rw [he]
  have hn : ‖T • x‖ ≤ P.L := by
    rw [norm_smul,Real.norm_of_nonneg hT.le]
    have hL : 0 < (P.L:ℝ) := P.radius_pos
    exact (mul_le_of_le_one_right hT.le hx).trans (by have := (div_le_iff₀ hL).mp hTL; linarith)
  have hv : (fun i ↦ (((T • x) i:ℝ):ℂ))=(T:ℂ) • realSlice x := by ext i; simp [realSlice]
  have hh := (Complex.nonneg_iff.mp (P.family.nonnegative _ hn)).1
  rw [hv,← physicalWienerModel_value P hp hT hTL x hx,← Complex.ofReal_pow,Complex.mul_re] at hh
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (pow_pos hT _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
