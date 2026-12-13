import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AdaptedFlagSample
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagWidths

/-! The hard plane in every sampled flag is a uniformly bounded graph in
the original curvature metric. Only the hard block of the sampled matrix
is inverted, so differently sized curvature axes may mix. -/

noncomputable section
open Set Matrix Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

abbrev HardFlagAxis (h : ℕ) := Unit ⊕ Fin h

def sampledHardMatrix {h : ℕ} (u : PhysicalFlagSample h) : Matrix (FlagAxis h) (HardFlagAxis h) ℝ :=
  fun i j ↦ (if i=Sum.inr j then 1/2 else 0)+u (some (Sum.inr j)) i

theorem sampled_hard_plane {h : ℕ} {u : PhysicalFlagSample h} {r s c a D : ℝ}
    (hu : u ∈ flagSamplingBox h c r s) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hc : 0 ≤ c) (hdim : (Fintype.card (FlagAxis h):ℝ)*c ≤ 1/4) (ha : 0 < a)
    (hD : 0 ≤ D) (d : HardFlagAxis h → ℝ) (hd : ∀ i, 0 < d i ∧ d i ≤ D*a) :
    ∃ (J : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
      (B : (HardFlagAxis h → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)), ∀ v,
      ‖J v‖ ≤ 4*D*a*‖v‖ ∧ ‖B v‖ ≤ D*‖v‖ ∧
      (∀ j, (sampledHardMatrix u).mulVec (J v) (Sum.inr j)=d j*v j) ∧
      ∀ i, (sampledHardMatrix u).mulVec (J v) (Sum.inl i)=a*B v i := by
  let I := HardFlagAxis h
  let E : Matrix I I ℝ := fun i j ↦ u (some (Sum.inr j)) (Sum.inr i)
  let A : Matrix (Fin 2) I ℝ := fun i j ↦ u (some (Sum.inr j)) (Sum.inl i)
  have hc' (i j : FlagAxis h) : |u (some j) i| ≤ c := by
    have hh := hu (some j) (mem_univ _)
    have H := abs_le.mpr ⟨hh.1 i,hh.2 i⟩
    exact H.trans (mul_le_of_le_one_right hc (flag_column_widths hr hrs hs hs₁ j i).2.1)
  have hcard : (Fintype.card I:ℝ)*c ≤ 1/4 := by
    apply le_trans _ hdim
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast Fintype.card_le_of_injective (Sum.inr : I → FlagAxis h) Sum.inr_injective
  obtain ⟨K,hK,_,hInv⟩ := perturbed_frame E hc hcard (fun i j ↦ hc' ..)
  let F : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) := LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfUnit (Units.mk0 (d i) (hd i).1.ne')
  let J := F.trans K.symm
  let B : (I → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := a⁻¹ • ((Matrix.toLin' A).comp J.toLinearMap)
  have hF (v : I → ℝ) (i : I) : F v i=d i*v i := rfl
  have hJ (v : I → ℝ) : ‖J v‖ ≤ 4*D*a*‖v‖ := by
    apply (hInv (F v)).trans
    have H : ‖F v‖ ≤ D*a*‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change |d i*v i| ≤ _
      rw [abs_mul,abs_of_pos (hd i).1]
      exact mul_le_mul (hd i).2 (norm_le_pi_norm v i) (abs_nonneg _) (mul_nonneg hD ha.le)
    linarith only [H]
  have hsoft (w : I → ℝ) (i : Fin 2) : |A.mulVec w i| ≤ (Fintype.card I:ℝ)*c*‖w‖ := by
    rw [mul_assoc]
    change |∑ j, A i j*w j| ≤ _
    apply abs_finite_sum_bound
    intro j
    rw [abs_mul]
    exact mul_le_mul (hc' ..) (norm_le_pi_norm w j) (abs_nonneg _) hc
  have he (v : I → ℝ) (i : Fin 2) : B v i=a⁻¹*A.mulVec (J v) i := rfl
  refine ⟨J,B,fun v ↦ ⟨hJ v,?_,?_,?_⟩⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    change |B v i| ≤ _
    rw [he,abs_mul,abs_of_pos (inv_pos.mpr ha),mul_comm,← div_eq_mul_inv,div_le_iff₀ ha]
    apply (hsoft (J v) i).trans
    apply (mul_le_mul hcard (hJ v) (norm_nonneg _) (by norm_num)).trans_eq
    ring
  · intro j
    have H := congrFun (hK (J v)) j
    have hJ' : K (J v)=F v := K.apply_symm_apply _
    rw [hJ',hF] at H
    rw [H]
    simp [sampledHardMatrix,Matrix.mulVec,dotProduct,E,I,add_mul,sum_add_distrib,ite_mul]
  · intro i
    rw [he,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    simp [sampledHardMatrix,Matrix.mulVec,dotProduct,A,I]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
