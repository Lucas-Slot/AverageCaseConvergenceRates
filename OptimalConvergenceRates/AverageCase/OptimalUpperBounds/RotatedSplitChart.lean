import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CurvatureFrames
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedStationarySplit

/-! Rotated analytic product charts with a fixed radius loss and a protected
normalized vertical Hessian. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def packLast (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n+1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p ↦ Fin.lastCases p.2 p.1
    invFun := fun z ↦ (fun i ↦ z i.castSucc,z (Fin.last n))
    left_inv := fun p ↦ by ext i <;> simp
    right_inv := fun z ↦ by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i
    map_add' := fun p q ↦ by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i
    map_smul' := fun c p ↦ by funext i; exact Fin.lastCases (by simp) (fun k ↦ by simp) i }

theorem packLast_bound {n : ℕ} (p : (Fin n → ℂ) × ℂ) : ‖packLast n p‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa [packLast,Prod.norm_def] using (le_max_right ‖p.1‖ ‖p.2‖)
  · simpa [packLast,Prod.norm_def] using (norm_le_pi_norm p.1 k).trans (le_max_left ‖p.1‖ ‖p.2‖)

theorem packLast_axis (n : ℕ) (z : ℂ) :
    packLast n (0,z) = z • Pi.single (Fin.last n) (1:ℂ) := by
  funext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [packLast,Pi.single_apply,Fin.castSucc_ne_last]

def splitFrameScale (n : ℕ) : ℝ := 1/(8*((n:ℝ)+1))

def rotatedSplitChart {n : ℕ} (Q : RealRotation (n+1)) :
    ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
  (splitFrameScale n:ℂ) • (complexRotation Q).comp (packLast n).toContinuousLinearMap

theorem rotatedSplitChart_axis {n : ℕ} (Q : RealRotation (n+1)) (z : ℂ) :
    rotatedSplitChart Q (0,z) = z • ((splitFrameScale n:ℂ) • complexRotation Q (Pi.single (Fin.last n) 1)) := by
  change (splitFrameScale n:ℂ) • complexRotation Q (packLast n (0,z)) = _
  rw [packLast_axis,map_smul,smul_comm]

theorem rotatedSplitChart_bound {n : ℕ} (Q : RealRotation (n+1)) (p : (Fin n → ℂ) × ℂ) :
    ‖rotatedSplitChart Q p‖ ≤ ‖p‖/8 := by
  have ha : 0 < splitFrameScale n := by dsimp [splitFrameScale]; positivity
  change ‖(splitFrameScale n:ℂ) • complexRotation Q (packLast n p)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  apply (mul_le_mul_of_nonneg_left (complexRotation_bound Q _) ha.le).trans
  calc _ ≤ splitFrameScale n*((n+1:ℕ)*‖p‖) := by gcongr; exact packLast_bound _
       _ = _ := by dsimp [splitFrameScale]; push_cast; field_simp

theorem rotatedSplitChart_real {n : ℕ} (Q : RealRotation (n+1)) (x : Fin n → ℝ) (t : ℝ) :
    ∃ y : Fin (n+1) → ℝ, rotatedSplitChart Q ((fun i ↦ (x i:ℂ)),(t:ℂ)) = fun i ↦ (y i:ℂ) := by
  let v : Fin (n+1) → ℝ := Fin.lastCases t x
  have hpack : packLast n ((fun i ↦ (x i:ℂ)),(t:ℂ)) = fun i ↦ (v i:ℂ) := by
    funext i
    exact Fin.lastCases (by simp [packLast,v]) (fun k ↦ by simp [packLast,v]) i
  use splitFrameScale n • realRotationFrame Q v
  change (splitFrameScale n:ℂ) • complexRotation Q (packLast n ((fun i ↦ (x i:ℂ)),(t:ℂ))) = _
  rw [hpack,complexRotation_real]
  ext i <;> simp [smul_eq_mul]

/-- Rotate a real positive second coefficient to the distinguished scalar
fiber. The bounds on the ambient analytic chart and its geometry are uniform
in the input and in the choice of direction. -/
theorem exists_normalized_vertical {n : ℕ} {f : (Fin (n+1) → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin (n+1) → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (1/4))) {M : ℝ} (hb : ∀ z ∈ closedBall 0 (1/4), ‖f z‖ ≤ M)
    (hn : ∀ x : Fin (n+1) → ℝ, ‖x‖ ≤ 1/4 → 0 ≤ f (fun i ↦ (x i:ℂ)))
    {v : Fin (n+1) → ℝ} (hv : ‖v‖ ≤ 1) {m : ℝ} (hm : 0 < m)
    (hcurv : m ≤ directionalCoeff p (fun i ↦ (v i:ℂ)) 2) :
    ∃ (Q : RealRotation (n+1)) (a : ℝ), 2*(m/((n:ℝ)+2)^2)*(splitFrameScale n)^2 ≤ a ∧
      let g := f ∘ rotatedSplitChart Q
      g 0 = f 0 ∧ AnalyticOnNhd ℂ g (ball 0 1) ∧ (∀ z ∈ ball 0 1, ‖g z‖ ≤ M) ∧
      (∀ x : Fin n → ℝ, ‖x‖ < 1 → NonnegativeDiameter (fun z ↦ g ((fun i ↦ (x i:ℂ)),z)) 1) ∧
      verticalDerivative (verticalDerivative g) 0 = (a:ℂ) := by
  obtain ⟨Q,hQ⟩ := rotation_of_curvature p hv hm hcurv
  let w := (splitFrameScale n:ℂ) • complexRotation Q (Pi.single (Fin.last n) 1)
  let a := 2*directionalCoeff p w 2
  have ha : 0 < splitFrameScale n := by dsimp [splitFrameScale]; positivity
  refine ⟨Q,a,?_,?_⟩
  · change _ ≤ 2*directionalCoeff p (((splitFrameScale n:ℝ):ℂ) • complexRotation Q (Pi.single (Fin.last n) 1)) 2
    rw [directionalCoeff_smul]
    linarith [mul_le_mul_of_nonneg_right hQ (sq_nonneg (splitFrameScale n))]
  intro g
  have hball (z : (Fin n → ℂ) × ℂ) (hz : z ∈ ball 0 1) :
      rotatedSplitChart Q z ∈ closedBall 0 (1/4) :=
    mem_closedBall_zero_iff.mpr ((rotatedSplitChart_bound Q z).trans (by linarith [mem_ball_zero_iff.mp hz]))
  have hg (z) (hz : z ∈ ball 0 1) : AnalyticAt ℂ g z := (hf _ (hball z hz)).comp ((rotatedSplitChart Q).analyticAt z)
  have hgn (x : Fin n → ℝ) (hx : ‖x‖ < 1) : NonnegativeDiameter (fun z ↦ g ((fun i ↦ (x i:ℂ)),z)) 1 := by
    intro t ht
    let x' (i : Fin n) : ℂ := x i
    have hx' : ‖x'‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i ↦ by simpa [x'] using norm_le_pi_norm x i)
    have hloc : (x',(t:ℂ)) ∈ ball 0 1 := mem_ball_zero_iff.mpr (max_lt (hx'.trans_lt hx) (mem_ball_zero_iff.mp ht))
    obtain ⟨y,hy⟩ := rotatedSplitChart_real Q x t
    change 0 ≤ f (rotatedSplitChart Q (x',(t:ℂ)))
    rw [hy]
    apply hn
    have H := hball _ hloc
    rw [mem_closedBall_zero_iff,hy] at H
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr fun i ↦ by
      simpa only [Complex.norm_real] using (norm_le_pi_norm _ i).trans H
  refine ⟨by simp [g],hg,fun z hz ↦ hb _ (hball z hz),hgn,?_⟩
  let l (z : ℂ) := f (z • w)
  have he : (fun z : ℂ ↦ g (0,z)) = l := by funext z; simp [g,l,w,rotatedSplitChart_axis]
  have hl (z : ℂ) (hz : z ∈ ball 0 1) : AnalyticAt ℂ l z := by
    rw [← he]
    exact (hg ((0:Fin n → ℂ),z) (by simpa [mem_ball_zero_iff,Prod.norm_def] using hz)).comp
      (f := fun z : ℂ ↦ ((0:Fin n → ℂ),z)) (analyticAt_const.prod analyticAt_id)
  have hn' : NonnegativeDiameter l 1 := by
    rw [← he]
    exact hgn 0 (by simp)
  have hvv := second_vertical hg (x := (0 : Fin n → ℂ)) (t := 0) (by simp)
  rw [he] at hvv
  exact hvv.symm.trans (directional_real_curvature hp w zero_lt_one hl hn')

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
