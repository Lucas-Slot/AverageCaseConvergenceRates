import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardGraphHessian

/-! A uniformly bounded inverse for the sampled soft and hard coordinates.
The small tilt of the soft columns in the hard directions also bounds
the hard displacement of the inverse. -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def softProjection (k : ℕ) : (Fin (2+k) → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd k i)

def hardProjection (k : ℕ) : (Fin (2+k) → ℂ) →L[ℂ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd 2 i)

theorem sampled_graph_inverse {k : ℕ}
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ))
    {m : ℝ} (hm : 0 ≤ m) (hsmall : ‖B‖ * m ≤ 1 / 8)
    (hsoft : ∀ v, ‖softProjection k (S v) - (1/2 : ℂ) • v‖ ≤ (1/4 : ℝ) * ‖v‖)
    (hhard : ∀ v, ‖hardProjection k (S v)‖ ≤ m * ‖v‖) :
    ∃ (X : (Fin (2+k) → ℂ) →L[ℂ] (Fin 2 → ℂ)) (Y : (Fin (2+k) → ℂ) →L[ℂ] (Fin k → ℂ)),
      (∀ w, S (X w) + hardGraphEmbedding B (Y w) = w) ∧
      (∀ v u, X (S v + hardGraphEmbedding B u) = v ∧ Y (S v + hardGraphEmbedding B u) = u) ∧
      (∀ w, ‖X w‖ ≤ 8 * (‖softProjection k w‖ + ‖B‖ * ‖hardProjection k w‖)) ∧
      ∀ w, ‖Y w‖ ≤ ‖hardProjection k w‖ + m * ‖X w‖ := by
  let s := softProjection k
  let t := hardProjection k
  let D := s - B.comp t
  let A := D.comp S
  have he (v) : A v = s (S v) - B (t (S v)) := rfl
  have hbound (v) : ‖v‖ ≤ 8 * ‖A v‖ := by
    have H₁ := hsoft v
    have H₂ := (B.le_opNorm (t (S v))).trans (mul_le_mul_of_nonneg_left (hhard v) (norm_nonneg _))
    have hb : ‖B (t (S v))‖ ≤ (1/8 : ℝ) * ‖v‖ := by
      exact H₂.trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))
    have hsum : (1/2 : ℂ) • v = A v + B (t (S v)) - (s (S v) - (1/2 : ℂ) • v) := by
      rw [he]; abel
    have hnorm : ‖(1/2 : ℂ) • v‖ = (1/2 : ℝ) * ‖v‖ := by rw [norm_smul]; norm_num
    have H := norm_sub_le (A v + B (t (S v))) (s (S v) - (1/2 : ℂ) • v)
    rw [← hsum, hnorm] at H
    linarith only [H, norm_add_le (A v) (B (t (S v))), hb, H₁]
  have hi : Function.Injective A := by
    intro v w h
    have H := hbound (v-w)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  let E := (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv
  let X := E.symm.toContinuousLinearMap.comp D
  let Y := t - (t.comp S).comp X
  have hX (w) : A (X w) = D w := E.apply_symm_apply _
  have hY (w) : Y w = t w - t (S (X w)) := rfl
  have hgs (v) : s (hardGraphEmbedding B v) = B v := funext (hardGraphEmbedding_values B v).1
  have hgt (v) : t (hardGraphEmbedding B v) = v := funext (hardGraphEmbedding_values B v).2
  have forward (w) : S (X w) + hardGraphEmbedding B (Y w) = w := by
    have hs : s (S (X w)) + B (Y w) = s w := by
      have hh := hX w
      change s (S (X w)) - B (t (S (X w))) = s w - B (t w) at hh
      rw [hY,map_sub]
      abel_nf at hh ⊢
      linear_combination (norm := abel) hh
    have ht : t (S (X w)) + Y w = t w := by rw [hY]; abel
    ext1 i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · change s (S (X w)) j + s (hardGraphEmbedding B (Y w)) j = s w j
      rw [hgs]
      exact congrFun hs j
    · change t (S (X w)) j + t (hardGraphEmbedding B (Y w)) j = t w j
      rw [hgt]
      exact congrFun ht j
  refine ⟨X,Y,forward,?_,?_,?_⟩
  · intro v u
    have hs : X (S v + hardGraphEmbedding B u) = v := by
      apply hi
      rw [hX, he]
      change s (S v + hardGraphEmbedding B u) - B (t (S v + hardGraphEmbedding B u)) = _
      rw [map_add,map_add,hgs,hgt,map_add]
      abel
    refine ⟨hs, ?_⟩
    rw [hY,hs,map_add,hgt]
    abel
  · intro w
    apply (hbound (X w)).trans
    rw [hX]
    change 8 * ‖s w - B (t w)‖ ≤ 8 * (‖s w‖ + ‖B‖ * ‖t w‖)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le (s w) (B (t w))).trans
      (add_le_add le_rfl (B.le_opNorm (t w)))) (by norm_num)
  · intro w
    rw [hY]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (hhard (X w)))

theorem sampled_graph_inverse_real {k : ℕ}
    (S : (Fin 2 → ℂ) →L[ℂ] (Fin (2+k) → ℂ)) (B : (Fin k → ℂ) →L[ℂ] (Fin 2 → ℂ))
    (hS : ∀ v, S (fun i ↦ conj (v i)) = fun i ↦ conj (S v i))
    (hB : ∀ u, B (fun i ↦ conj (u i)) = fun i ↦ conj (B u i))
    {X : (Fin (2+k) → ℂ) →L[ℂ] (Fin 2 → ℂ)} {Y : (Fin (2+k) → ℂ) →L[ℂ] (Fin k → ℂ)}
    (hf : ∀ w, S (X w) + hardGraphEmbedding B (Y w) = w)
    (hi : ∀ v u, X (S v + hardGraphEmbedding B u) = v ∧ Y (S v + hardGraphEmbedding B u) = u)
    {w : Fin (2+k) → ℂ} (hw : ∀ i, (w i).im = 0) :
    (∀ i, (X w i).im = 0) ∧ ∀ i, (Y w i).im = 0 := by
  let v := fun i ↦ conj (X w i)
  let u := fun i ↦ conj (Y w i)
  have he : S v + hardGraphEmbedding B u = w := by
    ext1 i
    have hh := congrFun (hf w) i
    rw [Pi.add_apply, ← Complex.conj_eq_iff_im.mpr (hw i), ← hh, Pi.add_apply, map_add]
    rw [show S v = _ from hS _]
    congr 1
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [(hardGraphEmbedding_values ..).1, (hardGraphEmbedding_values ..).1]
      exact congrFun (hB _) j
    · rw [(hardGraphEmbedding_values ..).2, (hardGraphEmbedding_values ..).2]
  have h := hi v u
  rw [he] at h
  exact ⟨fun i ↦ Complex.conj_eq_iff_im.mp (congrFun h.1.symm i),
    fun i ↦ Complex.conj_eq_iff_im.mp (congrFun h.2.symm i)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
