import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowMeasuredRows

/-! The exact change from outer signed Taylor rows to the micro-profile
rows. Spatial dilation multiplies the translated derivative of order
(k) by (L^k/L^4), including the fifth derivative in the exact
weak direction. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem micro_iterated_derivative (f : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ) {L : ℝ}
    (hL : 0 < L) (k : ℕ) (v : Fin k → Fin 2 → ℝ) :
    iteratedFDeriv ℝ k (microProfile f x L) y v =
      (L^4)⁻¹*L^k*iteratedFDeriv ℝ k f (x+L • y) v := by
  let T : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := (LinearEquiv.smulOfUnit (Units.mk0 L hL.ne')).toContinuousLinearEquiv
  let B : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (Units.mk0 ((L^4)⁻¹) (by positivity))).toContinuousLinearEquiv
  let g (z : Fin 2 → ℝ) := f (x+z)
  have he := T.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (T y)) k
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ] at he
  change iteratedFDeriv ℝ k (B ∘ (g ∘ T)) y v = _
  rw [B.iteratedFDeriv_comp_left,he]
  change (L^4)⁻¹*(iteratedFDeriv ℝ k (fun z ↦ f (x+z)) (L • y) (fun i ↦ L • v i))=_
  rw [iteratedFDeriv_comp_add_left,(iteratedFDeriv ℝ k f (x+L • y)).map_smul_univ (fun _ ↦ L) v]
  simp [mul_assoc,smul_eq_mul]

theorem micro_vertex_jet (f : (Fin 2 → ℝ) → ℝ) (x y e n : Fin 2 → ℝ) {L : ℝ}
    (hL : 0 < L) (k : ℕ) (i : Fin (k+1)) :
    vertexJets (microProfile f x L) e n k y i = (L^4)⁻¹*L^k*vertexJets f e n k (x+L • y) i := by
  unfold vertexJets vertexRows
  rw [micro_iterated_derivative f x y hL]
  ring

def microTaylorBlocks (L : ℝ) (q : BinaryJetBlocks) : BinaryJetBlocks :=
  ((L^2)⁻¹ • q.1,L⁻¹ • q.2.1,q.2.2)

theorem micro_taylor_blocks (f : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ) {L : ℝ} (hL : 0 < L) :
    binaryOutputEquiv (fun j ↦ binaryTaylorRow j (microProfile f x L) y) =
      microTaylorBlocks L (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f (x+L • y))) := by
  rw [vertex_output_rows,vertex_output_rows]
  apply Prod.ext
  · funext i
    dsimp only [microTaylorBlocks,Prod.fst,Pi.smul_apply,smul_eq_mul]
    rw [micro_vertex_jet f x y _ _ hL]
    change (L^4)⁻¹*L^2*_=(L^2)⁻¹*_
    field_simp
  · apply Prod.ext
    · funext i
      dsimp only [microTaylorBlocks,Prod.fst,Prod.snd,Pi.smul_apply,smul_eq_mul]
      rw [micro_vertex_jet f x y _ _ hL]
      change (L^4)⁻¹*L^3*_=L⁻¹*_
      field_simp
    · funext i
      dsimp only [microTaylorBlocks,Prod.fst,Prod.snd,Pi.smul_apply,smul_eq_mul]
      rw [micro_vertex_jet f x y _ _ hL]
      change (L^4)⁻¹*L^4*_=_
      rw [inv_mul_cancel₀ (pow_ne_zero _ hL.ne'),one_mul]

theorem outer_weak_fifth_at_origin (f : (Fin 2 → ℝ) → ℝ) (x y u : Fin 2 → ℝ)
    {L X M W : ℝ} (hL : 0 < L) (hu : u 0^2+u 1^2=1) (hX : 0 ≤ X) (hxy : ‖x+L • y‖ ≤ X)
    (hf : ∀ z ∈ closedBall 0 X, AnalyticAt ℝ f z)
    (h₆ : ∀ z ∈ closedBall 0 X, ‖iteratedFDeriv ℝ 6 f z‖ ≤ M)
    (h₅ : |unitWellCoeff (microProfile f x L) y u 0 5| ≤ W) :
    |unitWellCoeff f 0 u 0 5| ≤ W/L+M*‖x+L • y‖ := by
  let z := x+L • y
  let n := vertexNormal u
  let i : Fin 6 := 0
  have he := micro_vertex_jet f x y u n hL 5 i
  have hscale : (L^4)⁻¹*L^5=L := by field_simp
  rw [hscale] at he
  change |vertexJets (microProfile f x L) u n 5 y i| ≤ W at h₅
  rw [he,abs_mul,abs_of_pos hL] at h₅
  have hval : |vertexJets f u n 5 z i| ≤ W/L := (le_div_iff₀ hL).mpr ((mul_comm ..).le.trans h₅)
  have H := vertexJets_lipschitz (k := 5) (convex_closedBall (0 : Fin 2 → ℝ) X) hf h₆ (vertexFrame_norm hu).1
    (vertexFrame_norm hu).2 (mem_closedBall_self hX) (mem_closedBall_zero_iff.mpr hxy)
  rw [zero_sub,norm_neg] at H
  have hi := (norm_le_pi_norm (vertexJets f u n 5 0-vertexJets f u n 5 z) i).trans H
  change |vertexJets f u n 5 0 i-vertexJets f u n 5 z i| ≤ M*‖z‖ at hi
  change |vertexJets f u n 5 0 i| ≤ W/L+M*‖z‖
  calc _ = |vertexJets f u n 5 z i+(vertexJets f u n 5 0 i-vertexJets f u n 5 z i)| := by congr 1; abel
       _ ≤ _ := (abs_add_le ..).trans (add_le_add hval hi)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
