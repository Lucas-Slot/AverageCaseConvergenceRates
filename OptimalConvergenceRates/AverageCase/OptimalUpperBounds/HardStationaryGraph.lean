import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NearIdentityCoordinates

/-! Simultaneous elimination of the hard variables on a full parameter
disk. The displacement bound retains the small hard gradient at the base. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem hard_stationary_graph_closed {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (F : E × (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, AnalyticAt ℂ F (x,z))
    (hstart : ∀ x ∈ U, ‖F (x,0)‖ ≤ R/4)
    (hder : ∀ x ∈ U, ∀ z ∈ closedBall 0 R,
      ‖ContinuousLinearMap.id ℂ _ - (fderiv ℂ F (x,z)).comp (ContinuousLinearMap.inr ℂ E _)‖ ≤ 1/2) :
    ∃ G : E → (Fin n → ℂ), ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ ‖G x‖ ≤ 2*‖F (x,0)‖ ∧
      F (x,G x)=0 ∧ AnalyticAt ℂ G x ∧ (∀ z ∈ closedBall 0 R, F (x,z)=0 → z=G x) ∧
      ∀ S : Set (Fin n → ℂ), IsClosed S → 0 ∈ S → (∀ z ∈ closedBall 0 R, z ∈ S → z-F (x,z) ∈ S) → G x ∈ S := by
  let Y := Fin n → ℂ
  let J (x : E) (z : Y) := (fderiv ℂ F (x,z)).comp (ContinuousLinearMap.inr ℂ E Y)
  let T (x : E) (z : Y) := z-F (x,z)
  have hT (x : E) (hx : x ∈ U) (z : Y) (hz : z ∈ closedBall 0 R) :
      HasFDerivAt (T x) (ContinuousLinearMap.id ℂ Y-J x z) z := by
    have H : HasFDerivAt (fun z : Y ↦ (x,z)) (ContinuousLinearMap.inr ℂ E Y) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id z)
    exact (hasFDerivAt_id z).sub (((hf x hx z hz).differentiableAt.hasFDerivAt).comp z H)
  have hLip (x : E) (hx : x ∈ U) : LipschitzOnWith (1/2:NNReal) (T x) (closedBall 0 R) :=
    (convex_closedBall (0:Y) R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz ↦ (hT x hx z hz).hasFDerivWithinAt) (fun z hz ↦ by exact_mod_cast hder x hx z hz)
  have hnear (x : E) (hx : x ∈ U) (z : Y) (hz : z ∈ closedBall 0 R) :
      ‖T x z‖ ≤ ‖z‖/2+‖F (x,0)‖ := by
    have H := (lipschitzOnWith_iff_norm_sub_le.mp (hLip x hx)) hz (mem_closedBall_self hR.le)
    simp only [sub_zero,NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_one] at H
    have H' := norm_add_le (T x z-T x 0) (T x 0)
    rw [sub_add_cancel,show T x 0 = -F (x,0) by simp [T],norm_neg] at H'
    rw [show T x 0 = -F (x,0) by simp [T]] at H
    linarith
  obtain ⟨G,hG⟩ := analytic_stationary_graph hU (by positivity : 0 ≤ 3*R/4) (by linarith) T F
    (by norm_num : (1/2:NNReal)<1) hLip
    (fun x hx z hz ↦ (hnear x hx z hz).trans (by linarith [mem_closedBall_zero_iff.mp hz,hstart x hx]))
    (fun x _ z _ ↦ by simp [T])
    (fun x hx z hz ↦ hf x hx z (ball_subset_closedBall hz))
    (fun x hx z hz _ ↦ by
      have hi : Function.Injective (J x z) := by
        apply LinearMap.ker_eq_bot.mp
        rw [LinearMap.ker_eq_bot']
        intro v hv
        change J x z v=0 at hv
        have h := ((ContinuousLinearMap.id ℂ Y-J x z).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hder x hx z (ball_subset_closedBall hz)) (norm_nonneg v))
        simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,hv,sub_zero] at h
        exact norm_eq_zero.mp (by linarith [norm_nonneg v])
      exact ⟨(LinearEquiv.ofInjectiveEndo (J x z).toLinearMap hi).toContinuousLinearEquiv,rfl⟩)
  refine ⟨G,?_⟩
  intro x hx
  obtain ⟨hg,hf',ha,hu⟩ := hG x hx
  have H := hnear x hx (G x) (mem_closedBall_zero_iff.mpr (hg.trans (by linarith)))
  rw [show T x (G x)=G x by simp [T,hf']] at H
  refine ⟨hg,by linarith,hf',ha,hu,?_⟩
  intro S hS h₀ hSS
  let B := closedBall (0:Y) R ∩ S
  have hm : MapsTo (T x) B B := by
    intro z hz
    refine ⟨mem_closedBall_zero_iff.mpr ((hnear x hx z hz.1).trans ?_),hSS z hz.1 hz.2⟩
    linarith [mem_closedBall_zero_iff.mp hz.1,hstart x hx]
  have hlip := (hLip x hx).mono (inter_subset_left : B ⊆ closedBall 0 R)
  have hc : ContractingWith (1/2:NNReal) (hm.restrict (T x) B B) :=
    ⟨by norm_num,fun z w ↦ hlip z.property w.property⟩
  obtain ⟨w,hw,hfix,_⟩ := hc.exists_fixedPoint' (f := T x) (isClosed_closedBall.inter hS).isComplete hm
    (show (0:Y) ∈ B from ⟨mem_closedBall_self hR.le,h₀⟩) (edist_ne_top _ _)
  have hw₀ : F (x,w)=0 := by
    have hh : w-F (x,w)=w := hfix
    exact sub_eq_self.mp hh
  simpa only [← hu w hw.1 hw₀] using hw.2

theorem hard_stationary_graph {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (F : E × (Fin n → ℂ) → (Fin n → ℂ))
    (hf : ∀ x ∈ U, ∀ z ∈ closedBall 0 R, AnalyticAt ℂ F (x,z))
    (hstart : ∀ x ∈ U, ‖F (x,0)‖ ≤ R/4)
    (hder : ∀ x ∈ U, ∀ z ∈ closedBall 0 R,
      ‖ContinuousLinearMap.id ℂ _ - (fderiv ℂ F (x,z)).comp (ContinuousLinearMap.inr ℂ E _)‖ ≤ 1/2) :
    ∃ G : E → (Fin n → ℂ), ∀ x ∈ U, ‖G x‖ ≤ 3*R/4 ∧ ‖G x‖ ≤ 2*‖F (x,0)‖ ∧
      F (x,G x)=0 ∧ AnalyticAt ℂ G x ∧ ∀ z ∈ closedBall 0 R, F (x,z)=0 → z=G x := by
  obtain ⟨G,hG⟩ := hard_stationary_graph_closed hU hR F hf hstart hder
  refine ⟨G,fun x hx ↦ ?_⟩
  obtain ⟨hn,hb,hf',ha,hu,_⟩ := hG x hx
  exact ⟨hn,hb,hf',ha,hu⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
