import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage

/-! Every real point of the quarter disk has a real preimage under the
spatial component of the reverse deformation. -/

noncomputable section
open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem pairCharacter_real (W : BidiskWiener × BidiskWiener) (x y : ℝ)
    (hz : ‖((x:ℂ),(y:ℂ))‖ ≤ 1) : ∃ a b : ℝ, pairCharacter (x,y) hz W = ((a:ℂ),(b:ℂ)) := by
  obtain ⟨a,ha⟩ := wienerEval_real W.1 x y
  obtain ⟨b,hb⟩ := wienerEval_real W.2 x y
  exact ⟨a,b,Prod.ext ha hb⟩

theorem half_bidisk_real_image (Y : BidiskWiener × BidiskWiener)
    (hY : ‖Y - (1/2:ℝ) • bidiskVariables‖ ≤ 1/256)
    (x₁ x₂ : ℝ) (hx : ‖((x₁:ℂ),(x₂:ℂ))‖ ≤ 1/4) :
    ∃ a b : ℝ, ∃ hz : ‖((a:ℂ),(b:ℂ))‖ ≤ 1,
      pairCharacter (a,b) hz Y = ((x₁:ℂ),(x₂:ℂ)) := by
  let E := Y - (1/2:ℝ) • bidiskVariables
  let A := (1/4:ℝ) • bidiskVariables
  have ha : ‖A‖ ≤ 1/4 := by simp [A,norm_smul,bidiskVariables_norm]
  obtain ⟨W,hW,he⟩ := wiener_coordinate_right_inverse E A hY ha
  let z : ℂ × ℂ := ((4*x₁:ℝ),(4*x₂:ℝ))
  have hz : ‖z‖ ≤ 1 := by
    have hh : z=(4:ℝ) • ((x₁:ℂ),(x₂:ℂ)) := by ext1 <;> simp [z,Complex.real_smul]
    rw [hh,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith
  let w := pairCharacter z hz W
  have hw : ‖w‖ ≤ 1 := (pairCharacter_norm hz W).trans (hW.trans (by norm_num))
  obtain ⟨a,b,hab⟩ := pairCharacter_real W (4*x₁) (4*x₂) hz
  change w=((a:ℂ),(b:ℂ)) at hab
  refine ⟨a,b,hab ▸ hw,?_⟩
  suffices pairCharacter w hw Y=((x₁:ℂ),(x₂:ℂ)) by subst w; simpa only [← hab] using this
  have hsub : pairCharacter z hz (wienerSubst E.1 W,wienerSubst E.2 W) = pairCharacter w hw E :=
    Prod.ext (wienerSubst_eval _ (hW.trans (by norm_num)) hz) (wienerSubst_eval _ (hW.trans (by norm_num)) hz)
  have he' := congrArg (pairCharacter z hz) he
  rw [map_add,map_smul,hsub] at he'
  have hA : pairCharacter z hz A = ((x₁:ℂ),(x₂:ℂ)) := by
    rw [show A=(1/4:ℝ) • bidiskVariables from rfl,map_smul,pairCharacter_variables]
    ext1 <;> simp [z,Complex.real_smul] <;> ring
  have hY' : Y=(1/2:ℝ) • bidiskVariables+E := by dsimp [E]; abel
  rw [hY',map_add,map_smul,pairCharacter_variables,← hA]
  exact he'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
