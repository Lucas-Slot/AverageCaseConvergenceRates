import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WeightedTensorTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSlotWeights

/-! The moved witness gives the rectangle tested by the actual projective Gaussian law. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affine_tensor_apply {n k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (x : Fin n → ℝ) (W : ChartFrame n) (δ : Fin n → ℝ) (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun y ↦ f (x+W y)) δ v =
      iteratedFDeriv ℝ k f (x+W δ) (fun j ↦ W (v j)) := by
  let L := W.toContinuousLinearEquiv.toContinuousLinearMap
  let g (y : Fin n → ℝ) := f (x+y)
  have hg : ContDiff ℝ ⊤ g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ k (g ∘ L) δ v = _
  rw [L.iteratedFDeriv_comp_right hg δ (by simp),ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [show g = (fun y ↦ f (x+y)) from rfl, iteratedFDeriv_comp_add_left]
  rfl

theorem slotDirections_nonempty {h : ℕ} (j : DerivativeSlot h) : slotDirections j ≠ [] := by
  rcases j with p | ⟨k,s⟩
  · intro hn
    have H := congrArg List.length hn
    have hp := p.property.1
    simp [slotDirections] at H
    simp [softOrder,Fin.sum_univ_succ] at hp
    omega
  · cases s <;> simp [slotDirections]

/-- From estimates for the three ordered tensors, read off every independent jet slot
after both the point displacement and the column change. -/
theorem sampled_jet_of_tensors {h d : ℕ} (hd : 3 ≤ 2*d) (G : Form ((3+h)+1) (2*d))
    (x δ : Fin (3+h) → ℝ) (W K : ChartFrame (3+h)) {r a C : ℝ} (hr : 0 ≤ r)
    (hra : r ≤ a) (hC : 0 ≤ C) :
    let f (z : Fin (3+h) → ℝ) := affineProjectiveValue G (x + W z)
    let w := chartAxisWeight (h := h) r a
    let V (j : Fin (3+h)) := K (Pi.single j 1)
    (∀ i, |iteratedFDeriv ℝ 1 f δ (fun _ ↦ V i)| ≤ C*r^2*w i) →
    (∀ i j, |iteratedFDeriv ℝ 2 f δ (Fin.cons (V j) (fun _ ↦ V i))| ≤ C*w i*w j) →
    (∀ i j k, |iteratedFDeriv ℝ 3 f δ (Fin.cons (V k) (Fin.cons (V j) (fun _ ↦ V i)))|
      ≤ C*(w i+w j+w k)) →
    ∀ j : DerivativeSlot h, |projectiveTaylorBlock hd (x+W δ) (K.trans W) G (derivativeSlotEmbedding hd j)|
      ≤ (3*C)*jetWidth r a (slotKind j) := by
  intro f w V hg hH hT j
  have H := derivativeSlot_le_tensor hd j G (x+W δ) (K.trans W)
  let l := slotDirections j
  have he := affine_tensor_apply (contDiff_affineProjectiveValue G) x W δ (fun k ↦ V (l.get k))
  change |projectiveTaylorBlock _ _ _ _ _| ≤ |iteratedFDeriv ℝ l.length (affineProjectiveValue G) (x+W δ)
    (fun k ↦ W (V (l.get k)))| at H
  rw [← he] at H
  have bound (u : List (Fin (3+h))) (hn : u ≠ []) (hlen : u.length ≤ 3) :
      |iteratedFDeriv ℝ u.length f δ (fun k ↦ V (u.get k))| ≤ C*tensorWidth w r u := by
    rcases u with _ | ⟨i,u⟩
    · contradiction
    rcases u with _ | ⟨j,u⟩
    · simpa [tensorWidth,mul_assoc] using hg i
    rcases u with _ | ⟨k,u⟩
    · have htuple : (fun k : Fin 2 ↦ V ([i,j].get k)) = Fin.cons (V i) (fun _ ↦ V j) := by
        funext q; fin_cases q <;> rfl
      change |iteratedFDeriv ℝ 2 f δ (fun m : Fin 2 ↦ V ([i,j].get m))| ≤ _
      rw [htuple]
      simpa [tensorWidth,mul_assoc,mul_comm,mul_left_comm] using hH j i
    cases u with
    | nil =>
      have htuple : (fun m : Fin 3 ↦ V ([i,j,k].get m)) = Fin.cons (V i) (Fin.cons (V j) (fun _ ↦ V k)) := by
        funext q; fin_cases q <;> rfl
      change |iteratedFDeriv ℝ 3 f δ (fun m : Fin 3 ↦ V ([i,j,k].get m))| ≤ _
      rw [htuple]
      simpa [tensorWidth,add_assoc,add_comm,add_left_comm] using hT k j i
    | cons => simp at hlen; omega
  apply H.trans ((bound l (slotDirections_nonempty j) (slotDirections_length j)).trans _)
  have h := mul_le_mul_of_nonneg_left (slot_weight_width hr hra j) hC
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
