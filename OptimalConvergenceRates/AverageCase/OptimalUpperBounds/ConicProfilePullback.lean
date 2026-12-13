import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicNormalCorrection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerRealImage

/-! A small vertical Wiener displacement has a holomorphic real right
inverse on a fixed disk. Local square factors for the displaced function
therefore give factors for the original target with the same amplitude. -/

noncomputable section
open Set Metric Complex Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem conic_profile_pullback (D : BidiskWiener) (hD : ‖D‖ ≤ 1/256)
    (F : ℂ → ℂ → ℂ) {h B : ℝ} {m : ℕ}
    (hs : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1+wienerEval D (z 0,z 1))) (1/2) h B m) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/8) h B m := by
  let E : BidiskWiener × BidiskWiener := (0,diagonalWiener D (1/2) (1/2))
  have hE : ‖E‖ ≤ 1/256 := max_le (by norm_num [E]) ((diagonalWiener_bound _ (by norm_num) (by norm_num)).trans hD)
  let A := (1/4:ℝ) • bidiskVariables
  have hA : ‖A‖ ≤ 1/4 := by simp [A,norm_smul,bidiskVariables_norm]
  obtain ⟨W,hW,he⟩ := wiener_coordinate_right_inverse E A hE hA
  let input (z : Fin 2 → ℂ) : ℂ × ℂ := (4:ℂ) • (z 0,z 1)
  have hi {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ 1/8) : ‖input z‖ ≤ 1/2 := by
    have hh : ‖(z 0,z 1)‖ ≤ ‖z‖ := max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
    dsimp only [input]
    rw [norm_smul,show ‖(4:ℂ)‖ = 4 by norm_num]; linarith
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![wienerEval W.1 (input z)/2,wienerEval W.2 (input z)/2]
  have hid (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/8) :
      φ z 0 = z 0 ∧ φ z 1+wienerEval D (φ z 0,φ z 1) = z 1 := by
    let u := input z
    have hu : ‖u‖ ≤ 1 := (hi hz).trans (by norm_num)
    let w := pairCharacter u hu W
    have hw : ‖w‖ ≤ 1 := (pairCharacter_norm hu W).trans (hW.trans (by norm_num))
    have hsub : pairCharacter u hu (wienerSubst E.1 W,wienerSubst E.2 W) = pairCharacter w hw E :=
      Prod.ext (wienerSubst_eval _ (hW.trans (by norm_num)) hu) (wienerSubst_eval _ (hW.trans (by norm_num)) hu)
    have H := congrArg (pairCharacter u hu) he
    rw [map_add,map_smul,hsub,show A = (1/4:ℝ) • bidiskVariables from rfl,map_smul,pairCharacter_variables] at H
    have h₀ := congrArg Prod.fst H
    have h₁ := congrArg Prod.snd H
    change (1/2:ℝ) • w.1+wienerCharacter w hw 0 = (1/4:ℝ) • u.1 at h₀
    change (1/2:ℝ) • w.2+wienerEval (diagonalWiener D (1/2) (1/2)) w = (1/4:ℝ) • u.2 at h₁
    rw [diagonalWiener_eval D (by norm_num) (by norm_num) hw] at h₁
    change w.1/2=z 0 ∧ w.2/2+wienerEval D (w.1/2,w.2/2)=z 1
    rw [map_zero,add_zero] at h₀
    change (1/2:ℝ) • w.1=(1/4:ℝ) • ((4:ℂ)*z 0) at h₀
    change (1/2:ℝ) • w.2+wienerEval D (_,_)=(1/4:ℝ) • ((4:ℂ)*z 1) at h₁
    simp only [Complex.real_smul] at h₀ h₁
    push_cast at h₀ h₁
    constructor
    · linear_combination h₀
    · convert h₁ using 1 <;> first | ring | (congr 2 <;> ring)
  apply hs.pullback φ
  · intro z hz
    have hz' : input z ∈ ball 0 1 := mem_ball_zero_iff.mpr ((hi hz).trans_lt (by norm_num))
    let P := (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.proj 1)
    have ha : AnalyticAt ℂ input z := ((4:ℂ) • P).analyticAt z
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact ((wienerEval_analytic W.1 _ hz').comp ha).div_const
    · exact ((wienerEval_analytic W.2 _ hz').comp ha).div_const
  · intro z hz
    have h (U : BidiskWiener) (hh : ‖U‖ ≤ ‖W‖) : ‖wienerEval U (input z)/2‖ ≤ 1/2 := by
      have hh' := (wienerEval_norm U ((hi hz).trans (by norm_num))).trans (hh.trans hW)
      rw [norm_div]; norm_num; linarith
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i
    · exact h _ (le_max_left ..)
    · exact h _ (le_max_right ..)
  · intro x hx
    let z := realSlice x
    have hz := (norm_realSlice_le x).trans hx
    have hi' : input z = (((4*x 0 : ℝ):ℂ),((4*x 1 : ℝ):ℂ)) := by ext1 <;> simp [input,z,realSlice]
    obtain ⟨v,hv⟩ := wienerEval_real W.1 (4*x 0) (4*x 1)
    obtain ⟨u,hu⟩ := wienerEval_real W.2 (4*x 0) (4*x 1)
    push_cast at hv hu
    have hφ : φ z = realSlice ![v/2,u/2] := by
      funext i
      fin_cases i <;> simp [φ,realSlice,hi',hv,hu]
    refine ⟨![v/2,u/2],hφ,?_⟩
    change F (z 0) (z 1) = _
    rw [← hφ,(hid z hz).2,(hid z hz).1]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
