import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryConicTrace
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicNormalCorrection

/-! The entire perturbation left after the vertical stationary change,
in Wiener norm on the fixed bidisk. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem conic_shift_remainder (a : ℝ) (P A B D : BidiskWiener) (hD : ‖D‖ ≤ 1/2) :
    ∃ E : BidiskWiener,
      ‖E‖ ≤ 2*(1+|a|)*‖D‖+‖D‖^2+‖P‖+‖A‖+‖B‖ ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        conicPerturbation a (fun x ↦ wienerEval P (x,0)) A B x (y+wienerEval D (x,y)) =
          (x*y+(a:ℂ))^2+wienerEval E (x,y) := by
  let c := seriesMonomial (1,1) + a • seriesMonomial (0,0)
  let u := wienerShift (1,0) D
  let Z := (1/2:ℝ) • conicGraphInput D
  let E := (2:ℝ) • wienerMul c u + wienerMul u u + diagonalWiener P 1 0 +
    wienerSubst A Z + wienerShift (1,0) (wienerSubst B Z)
  have hc : ‖c‖ ≤ 1+|a| := by
    exact (norm_add_le ..).trans_eq (by simp [norm_smul,Real.norm_eq_abs])
  have hs (F : BidiskWiener) : ‖wienerShift (1,0) F‖ ≤ ‖F‖ := ((wienerShift _).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerShift_norm _))
  have hu : ‖u‖ ≤ ‖D‖ := hs D
  have hZ : ‖Z‖ ≤ 1 := by
    rw [show Z = (1/2:ℝ) • conicGraphInput D from rfl,norm_smul]
    norm_num
    linarith only [conicGraphInput_norm hD]
  refine ⟨E,?_,?_⟩
  · have hh := (wienerMul_bound c u).trans (mul_le_mul hc hu (norm_nonneg _) (by positivity))
    have hh' := (wienerMul_bound u u).trans (mul_le_mul hu hu (norm_nonneg _) (norm_nonneg _))
    apply (norm_add_le ..).trans
    apply (add_le_add ((norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (norm_add_le ..) (diagonalWiener_bound P (by norm_num) (by norm_num))))
      (wienerSubst_norm A hZ))) ((hs _).trans (wienerSubst_norm B hZ))).trans
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hh,hh']
  intro x y hx hy
  let z := (x,y)
  have hz : ‖z‖ ≤ 1 := max_le hx hy
  have hm (i : ℕ × ℕ) : wienerCharacter z hz (seriesMonomial i) = bidiskMonomial i z :=
    coefficientSeriesLift_monomial ..
  have hec : wienerEval c z = x*y+(a:ℂ) := by
    change wienerCharacter z hz (_+_) = _
    simp [hm,Complex.real_smul,bidiskMonomial,z]
  have heu : wienerEval u z = x*wienerEval D z := by
    simpa [u,bidiskMonomial,z] using wienerEval_shift (1,0) D hz
  have heZ : (wienerEval Z.1 z,wienerEval Z.2 z) = (x/4,(y+wienerEval D z)/4) := by
    have H := conicGraphInput_eval D hz
    have HH : pairCharacter z hz Z = (1/2:ℝ) • (z.1/2,(z.2+wienerEval D z)/2) := by
      change pairCharacter z hz ((1/2:ℝ) • conicGraphInput D) = _
      rw [map_smul]
      exact congrArg _ H
    change pairCharacter z hz Z = _
    rw [HH]
    ext1 <;> simp [Complex.real_smul,z] <;> ring
  change _ = (x*y+(a:ℂ))^2 + wienerCharacter z hz E
  simp only [E,map_add,map_smul,Complex.real_smul,wienerCharacter_eval,wienerEval_mul _ _ hz,
    wienerEval_shift _ _ hz,diagonalWiener_eval P (by norm_num : |(1:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1) hz,
    wienerSubst_eval _ hZ hz,heZ,hec,heu]
  simp [conicPerturbation,z,bidiskMonomial]
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
