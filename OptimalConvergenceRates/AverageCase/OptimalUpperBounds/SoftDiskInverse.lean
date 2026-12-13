import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSoftValue

/-! The exact coordinate inverse maps the real soft disk into the real
soft disk with hard coordinate zero. This preserves the small-value
bound at target scale. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem soft_disk_inverse {h : ℕ} {R : ℝ} (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ))
    (hI : ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖) (hreal : ∀ z ∈ ball 0 R, (∀ i, (z i).im = 0) → ∀ i, (I z i).im = 0)
    (hfix : ∀ z ∈ ball 0 R, ∀ i ∉ univ.map (softFlagEmbedding h), I z i = z i)
    (x : Fin 2 → ℝ) (hx : ‖x‖ < R) :
    let e := packFlagProduct h
    ∃ v : Fin 2 → ℝ, e.symm (I (e (realSlice x,0))) = (realSlice v,0) ∧ ‖v‖ ≤ 8*‖x‖ := by
  intro e
  let z := e (realSlice x,0)
  have hn : ‖z‖ = ‖x‖ := (norm_packFlagProduct _).trans (by simp [Prod.norm_def,norm_realSlice_eq])
  have hz : z ∈ ball 0 R := mem_ball_zero_iff.mpr (hn.trans_lt hx)
  have hr (i : Fin (3+h)) : (z i).im = 0 := by
    obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
    cases j with
    | inl j => rw [show z (flagAxisEquiv h (.inl j)) = realSlice x j from (packFlagProduct_axes ..).1 j]; rfl
    | inr j => rw [show z (flagAxisEquiv h (.inr j)) = 0 from (packFlagProduct_axes ..).2 j]; rfl
  obtain ⟨v,w,he⟩ := packFlagProduct_symm_real _ (hreal _ hz hr)
  have hpack : I z = e (realSlice v,realSlice w) := (e.apply_symm_apply _).symm.trans (congrArg e he)
  have hzero : realSlice w = 0 := by
    ext1 j
    obtain ⟨i,rfl⟩ := (hardFlagIndex h).surjective j
    have hi : flagAxisEquiv h (.inr i) ∉ univ.map (softFlagEmbedding h) := by
      rintro H
      obtain ⟨j,_,hj⟩ := mem_map.mp H
      have hh : (Sum.inl j : FlagAxis h) = Sum.inr i := (flagAxisEquiv h).injective hj
      cases hh
    calc realSlice w (hardFlagIndex h i) = e (realSlice v,realSlice w) (flagAxisEquiv h (.inr i)) :=
           ((packFlagProduct_axes (realSlice v,realSlice w)).2 i).symm
         _ = I z (flagAxisEquiv h (.inr i)) := congrFun hpack.symm _
         _ = z _ := hfix _ hz _ hi
         _ = _ := (packFlagProduct_axes (realSlice x,0)).2 i
  rw [hzero] at he hpack
  refine ⟨v,he,?_⟩
  have hh := hI _ hz
  rw [hn,hpack] at hh
  change ‖packFlagProduct h (realSlice v,0)‖ ≤ _ at hh
  simpa only [norm_packFlagProduct,Prod.norm_def,norm_realSlice_eq,norm_zero,max_eq_left (norm_nonneg _)] using hh

theorem stationary_soft_disk_value {h : ℕ} {R σ A : ℝ} (hσR : σ < R)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (hI : ∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖)
    (hreal : ∀ z ∈ ball 0 R, (∀ i, (z i).im = 0) → ∀ i, (I z i).im = 0)
    (hfix : ∀ z ∈ ball 0 R, ∀ i ∉ univ.map (softFlagEmbedding h), I z i = z i)
    (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ) (b : (Fin 2 → ℂ) → ℂ)
    (hb : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ σ → (b (realSlice x)).re ≤
      (f ((packFlagProduct h).symm (I (packFlagProduct h (realSlice x,0))))).re)
    (hf : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 8*σ → (f (realSlice v,0)).re ≤ A*σ^4) :
    ∀ x : Fin 2 → ℝ, ‖x‖ ≤ σ → (b (realSlice x)).re ≤ A*σ^4 := by
  intro x hx
  obtain ⟨v,he,hv⟩ := soft_disk_inverse I hI hreal hfix x (hx.trans_lt hσR)
  apply (hb x hx).trans
  rw [he]
  exact hf v (hv.trans (by linarith))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
