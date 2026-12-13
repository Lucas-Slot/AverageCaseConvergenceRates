import OptimalConvergenceRates.AverageCase.Kostlan.OrderedTaylorComponents
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagSlotCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates

/-! The ten independent jet blocks realized as ordered components of the derivative
tensors at the sampled physical center and frame. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def slotDirections {h : ℕ} : DerivativeSlot h → List (Fin (3+h))
  | .inl p => List.replicate (p.val 0).val (Fin.castAdd h (0:Fin 3)) ++
      List.replicate (p.val 1).val (Fin.castAdd h (1:Fin 3)) ++
      List.replicate (p.val 2).val (Fin.castAdd h (2:Fin 3))
  | .inr (j,none) => [Fin.natAdd 3 j]
  | .inr (j,some i) => [Fin.castAdd h i,Fin.natAdd 3 j]

private theorem partialExponent_count {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    partialExponent l i = l.count i := by
  induction l with
  | nil => simp [partialExponent]
  | cons j l ih =>
    by_cases h : j = i <;> simp [partialExponent,List.count_cons,Finsupp.single_apply,h,ih,eq_comm]

theorem slotDirections_exponent {h : ℕ} (j : DerivativeSlot h) (i : Fin (3+h)) :
    partialExponent (slotDirections j).reverse i = slotExponent j i := by
  have hdis (s : Fin 3) (j : Fin h) : Fin.castAdd h s ≠ Fin.natAdd 3 j := by
    intro H
    have H' := congrArg Fin.val H
    simp only [Fin.val_castAdd,Fin.val_natAdd] at H'
    omega
  have hdis' (s : Fin 3) (j : Fin h) := (hdis s j).symm
  rw [partialExponent_count,List.count_reverse]
  rcases j with p | ⟨k,s⟩
  · refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) i
    · fin_cases t <;> simp [slotDirections,slotExponent,List.count_replicate,hdis,hdis']
    · simp [slotDirections,slotExponent,List.count_replicate,hdis,hdis']
  · cases s with
    | none =>
      refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) i
      · simp [slotDirections,slotExponent,hdis,hdis']
      · by_cases ht : k = t <;> simp_all [slotDirections,slotExponent] <;> grind
    | some s =>
      refine Fin.addCases (fun t ↦ ?_) (fun t ↦ ?_) i
      · by_cases ht : s = t <;> simp_all [slotDirections,slotExponent,List.count_cons] <;> grind
      · by_cases ht : k = t <;> simp_all [slotDirections,slotExponent,List.count_cons] <;> grind

theorem slotDirections_length {h : ℕ} (j : DerivativeSlot h) : (slotDirections j).length ≤ 3 := by
  have H := slotExponent_order j
  simp_rw [← slotDirections_exponent] at H
  rwa [← Finsupp.degree_eq_sum,partialExponent_degree,List.length_reverse] at H

/-- A bound for the actual tensor component in the sampled columns implies the same
bound for its Taylor slot. Repeated coordinates only improve the inequality. -/
theorem derivativeSlot_le_tensor {h d : ℕ} (hd : 3 ≤ 2*d) (j : DerivativeSlot h)
    (G : Form ((3+h)+1) (2*d)) (x : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) :
    let l := slotDirections j
    |projectiveTaylorBlock hd x U G (derivativeSlotEmbedding hd j)| ≤
      |iteratedFDeriv ℝ l.length (affineProjectiveValue G) x (fun k ↦ U (Pi.single (l.get k) 1))| := by
  intro l
  have hl : l.reverse.length ≤ 3 := by simpa [l] using slotDirections_length j
  have he : partialJetIndex hd l.reverse hl = derivativeSlotEmbedding hd j := by
    apply Subtype.ext
    apply tangentExponent_injective
    ext i
    rw [partialJetIndex_exponent]
    change partialExponent (slotDirections j).reverse i =
      ((poleTaylorIndex (slotExponent j) ((slotExponent_order j).trans hd)).val i.castSucc).val
    rw [poleTaylorIndex_castSucc,slotDirections_exponent]
  have H := projectiveTaylorBlock_abs_le_partial hd G x U l.reverse hl
  rw [he] at H
  have hh := tensor_affine_coordinates (contDiff_affineProjectiveValue G) x U l.get
  rw [List.ofFn_get] at hh
  rwa [hh] at H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
