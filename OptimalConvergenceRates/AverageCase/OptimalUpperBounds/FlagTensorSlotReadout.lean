import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedFlagSlotBounds

/-! Recovering ordered gradient, Hessian and cubic entries from the sampled
Taylor coefficients. Each repeated direction costs at most its factorial. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem partialExponent_le_length {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    partialExponent l i ≤ l.length := by
  induction l with
  | nil => simp [partialExponent]
  | cons j l ih =>
    by_cases h : j = i <;> simp [partialExponent, Finsupp.single_apply, h, ih] <;> omega

private theorem partialMultiplicity_le_factorial {n : ℕ} (l : List (Fin n)) :
    partialMultiplicity l 0 ≤ l.length.factorial := by
  induction l with
  | nil => simp [partialMultiplicity]
  | cons i l ih =>
    simp only [partialMultiplicity, zero_add, List.length_cons, Nat.factorial_succ]
    exact (Nat.mul_le_mul ih (Nat.succ_le_succ (partialExponent_le_length l i))).trans_eq (Nat.mul_comm ..)

private theorem partialIndex_eq_slot {h d : ℕ} (hd : 3 ≤ 2*d) (l : List (Fin (3+h)))
    (hl : l.length ≤ 3) (s : DerivativeSlot h) (he : ∀ i, partialExponent l i = slotExponent s i) :
    partialJetIndex hd l hl = derivativeSlotEmbedding hd s := by
  apply Subtype.ext
  apply tangentExponent_injective
  ext i
  rw [partialJetIndex_exponent]
  change partialExponent l i = ((poleTaylorIndex (slotExponent s) ((slotExponent_order s).trans hd)).val i.castSucc).val
  rw [poleTaylorIndex_castSucc, he]

theorem tensorComponent_le_partialJet {n d k : ℕ} (hd : 3 ≤ 2*d) (hk : k ≤ 3)
    (F : Form (n+1) (2*d)) (p : Fin n → ℝ) (U : ChartFrame n) (I : Fin k → Fin n) :
    let l := (List.ofFn I).reverse
    |tensorComponent (fun z ↦ affineProjectiveValue F (p + U z)) I 0| ≤
      6 * |projectiveTaylorBlock hd p U F (partialJetIndex hd l (by simpa [l] using hk))| := by
  intro l
  have hl : l.length ≤ 3 := by simpa [l] using hk
  have hf : ContDiff ℝ ⊤ (fun z ↦ affineProjectiveValue F (p+U z)) :=
    (contDiff_affineProjectiveValue F).comp (contDiff_const.add U.toContinuousLinearEquiv.contDiff)
  rw [tensorComponent, ← tensor_coordinate_partial hf, projectiveTaylorBlock_mixedPartial hd F p U l hl,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast (partialMultiplicity_le_factorial l).trans (Nat.factorial_le hl)

theorem tensorComponent_le_flag_slot {h d k : ℕ} (hd : 3 ≤ 2*d) (hk : k ≤ 3)
    (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (I : Fin k → Fin (3+h)) (s : DerivativeSlot h)
    (he : ∀ j, partialExponent (List.ofFn I).reverse j = slotExponent s j) :
    |tensorComponent (fun z ↦ affineProjectiveValue F (p + U z)) I 0| ≤
      6 * |projectiveTaylorBlock hd p U F (derivativeSlotEmbedding hd s)| := by
  exact (tensorComponent_le_partialJet hd hk F p U I).trans_eq (by rw [partialIndex_eq_slot hd _ _ s he])

private def softWordSlot (l : List (Fin 3)) (h₁ : 1 ≤ l.length) (h₃ : l.length ≤ 3) : SoftSlot :=
  let v (i : Fin 3) : Fin 4 := ⟨partialExponent l i, by have := partialExponent_le_length l i; omega⟩
  have hv : softOrder v = l.length := by
    change ∑ i, partialExponent l i = _
    rw [← Finsupp.degree_eq_sum, partialExponent_degree]
  ⟨v, hv.symm ▸ And.intro h₁ h₃⟩

private theorem hard_soft_axis_ne {h : ℕ} (i : Fin h) (j : Fin 3) : Fin.natAdd 3 i ≠ Fin.castAdd h j := by
  intro he
  have H := congrArg Fin.val he
  simp only [Fin.val_natAdd, Fin.val_castAdd] at H
  omega

private theorem partialExponent_softWord (h : ℕ) (l : List (Fin 3)) (i : Fin (3+h)) :
    partialExponent (l.map (Fin.castAdd h)) i =
      Fin.addCases (fun j ↦ partialExponent l j) (fun _ ↦ 0) i := by
  induction l with
  | nil => refine Fin.addCases (fun j ↦ by simp [partialExponent]) (fun j ↦ by simp [partialExponent]) i
  | cons j l ih =>
    revert ih
    refine Fin.addCases (fun t ih ↦ ?_) (fun t ih ↦ ?_) i
    · simp [partialExponent, Finsupp.single_apply, ih]
    · simp [partialExponent, Finsupp.single_apply, ih, (hard_soft_axis_ne t j).symm]

private theorem raw_soft_word_bound {h d k : ℕ} (hd : 3 ≤ 2*d) (h₁ : 1 ≤ k) (h₃ : k ≤ 3)
    (F : Form ((3+h)+1) (2*d)) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    {C r a : ℝ} (hbox : ∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p U F
      (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s)) (I : Fin k → Fin 3) :
    let l := (List.ofFn I).reverse
    let s := softWordSlot l (by simpa [l] using h₁) (by simpa [l] using h₃)
    |tensorComponent (fun z ↦ affineProjectiveValue F (p+U z)) (fun j ↦ Fin.castAdd h (I j)) 0| ≤
      6*C*jetWidth r a (softKind s) := by
  intro l s
  have hlist : (List.ofFn fun j ↦ Fin.castAdd h (I j)).reverse = l.map (Fin.castAdd h) := by
    simp [l, List.map_ofFn, Function.comp_def]
  have h := tensorComponent_le_flag_slot hd h₃ F p U (fun j ↦ Fin.castAdd h (I j)) (.inl s) (fun j ↦ by
    rw [hlist, partialExponent_softWord]
    rfl)
  exact h.trans ((mul_le_mul_of_nonneg_left (hbox (.inl s)) (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by
    change 6*(C*jetWidth r a (softKind s)) = _
    ring))

private def wordKind {k : ℕ} (I : Fin k → Fin 3) (h₁ : 1 ≤ k) (h₃ : k ≤ 3) : Fin 10 :=
  softKind (softWordSlot (List.ofFn I).reverse (by simpa using h₁) (by simpa using h₃))

private theorem first_word_kind (i : Fin 3) :
    wordKind (firstAxis i) (by decide) (by decide) = if i = 2 then 1 else 0 := by
  fin_cases i <;> norm_num [wordKind, softKind, softWordSlot, softOrder, Fin.sum_univ_succ,
      firstAxis, secondAxes, thirdAxes, List.ofFn_succ, Finsupp.single_apply, partialExponent]

private theorem second_word_kind (i j : Fin 3) :
    wordKind (secondAxes i j) (by decide) (by decide) =
      if i = 2 then (if j = 2 then 6 else 4) else (if j = 2 then 4 else 3) := by
  fin_cases i <;> fin_cases j <;> norm_num [wordKind, softKind, softWordSlot, softOrder, Fin.sum_univ_succ,
      firstAxis, secondAxes, thirdAxes, List.ofFn_succ, Finsupp.single_apply, partialExponent]

private theorem third_word_kind (i j k : Fin 3) :
    wordKind (thirdAxes i j k) (by decide) (by decide) =
      if i = 2 ∨ j = 2 ∨ k = 2 then 9 else 8 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [wordKind, softKind, softWordSlot, softOrder, Fin.sum_univ_succ,
      firstAxis, secondAxes, thirdAxes, List.ofFn_succ, Finsupp.single_apply, partialExponent]

/-- All ordered derivatives involving only the first three directions obey
their tensor weights in the frame recorded by the raw Taylor box. -/
theorem first_three_axis_tensor_bounds {h d : ℕ} (hd : 3 ≤ 2*d) (F : Form ((3+h)+1) (2*d))
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) {C r a : ℝ} (hC : 0 ≤ C)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hbox : ∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p U F
      (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s)) :
    let f (z : Fin (3+h) → ℝ) := affineProjectiveValue F (p+U z)
    let w := chartAxisWeight (h := h) r a
    let j := Fin.castAdd h (n := 3)
    (∀ i, |tensorComponent f (firstAxis (j i)) 0| ≤ 6*C*r^2*w (j i)) ∧
    (∀ i k, |tensorComponent f (secondAxes (j i) (j k)) 0| ≤ 6*C*w (j i)*w (j k)) ∧
    (∀ i k m, |tensorComponent f (thirdAxes (j i) (j k) (j m)) 0| ≤ 6*C*(w (j i)+w (j k)+w (j m))) := by
  intro f w j
  have hw (i : Fin 3) : w (j i) = if i = 2 then a else r := by simp [w, j, chartAxisWeight]
  have read {k : ℕ} (I : Fin k → Fin 3) (h₁ : 1 ≤ k) (h₃ : k ≤ 3) :
      |tensorComponent f (fun m ↦ j (I m)) 0| ≤ 6*C*jetWidth r a (wordKind I h₁ h₃) :=
    raw_soft_word_bound hd h₁ h₃ F p U hbox I
  refine ⟨fun i ↦ ?_, fun i k ↦ ?_, fun i k m ↦ ?_⟩
  · have hh := read (firstAxis i) (by decide) (by decide)
    apply hh.trans_eq
    rw [first_word_kind, hw]
    by_cases h : i = 2 <;> simp [h, jetWidth] <;> ring
  · have he : (fun t ↦ j (secondAxes i k t)) = secondAxes (j i) (j k) := by funext t; fin_cases t <;> rfl
    have hh := read (secondAxes i k) (by decide) (by decide)
    rw [he] at hh
    apply hh.trans_eq
    rw [second_word_kind, hw, hw]
    by_cases hi : i = 2 <;> by_cases hk : k = 2 <;> simp [hi, hk, jetWidth] <;> ring
  · have he : (fun t ↦ j (thirdAxes i k m t)) = thirdAxes (j i) (j k) (j m) := by
      funext t; fin_cases t <;> rfl
    have hh := read (thirdAxes i k m) (by decide) (by decide)
    rw [he] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [third_word_kind, hw, hw, hw]
    by_cases hi : i = 2 <;> by_cases hk : k = 2 <;> by_cases hm : m = 2 <;>
      simp [hi, hk, hm, jetWidth] <;> linarith only [hr, ha]

private theorem mixed_hard_exponent {h : ℕ} (s : Fin 3) (t : Fin h) :
    ∀ x : Fin (3+h), partialExponent [Fin.castAdd h s, Fin.natAdd 3 t] x = slotExponent (.inr (t, some s)) x := by
  intro x
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x
  · by_cases hi : s = i <;>
      simp [slotExponent, partialExponent, Finsupp.single_apply, hard_soft_axis_ne, hi]
  · have hn := (hard_soft_axis_ne i s).symm
    by_cases hi : t = i <;> simp [slotExponent, partialExponent, Finsupp.single_apply, hn, hi, eq_comm]

/-- Every first derivative and mixed second derivative containing exactly one
outer direction has a measured slot in the enlarged flag rectangle. -/
theorem outer_axis_tensor_bounds {h d : ℕ} (hd : 3 ≤ 2*d) (F : Form ((3+h)+1) (2*d))
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) {C r a : ℝ}
    (hbox : ∀ s : DerivativeSlot h, |projectiveTaylorBlock hd p U F
      (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s)) :
    let f (z : Fin (3+h) → ℝ) := affineProjectiveValue F (p+U z)
    let w := chartAxisWeight (h := h) r a
    ∀ t : Fin h, let v := Fin.natAdd 3 t
    |tensorComponent f (firstAxis v) 0| ≤ 6*C*r^2 ∧
      ∀ s : Fin 3, let u := Fin.castAdd h s
        |tensorComponent f (secondAxes u v) 0| ≤ 6*C*w u ∧ |tensorComponent f (secondAxes v u) 0| ≤ 6*C*w u := by
  intro f w t v
  have read {k : ℕ} (hk : k ≤ 3) (I : Fin k → Fin (3+h)) (s : DerivativeSlot h)
      (he : ∀ j, partialExponent (List.ofFn I).reverse j = slotExponent s j) :
      |tensorComponent f I 0| ≤ 6*C*jetWidth r a (slotKind s) :=
    (tensorComponent_le_flag_slot hd hk F p U I s he).trans
      ((mul_le_mul_of_nonneg_left (hbox s) (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring))
  constructor
  · apply (read (by decide) (firstAxis v) (.inr (t, none)) ?_).trans_eq
    · simp [slotKind, hardKind, jetWidth]
    · intro x
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x
      · simp [firstAxis, List.ofFn_succ, partialExponent, Finsupp.single_apply, v, slotExponent, hard_soft_axis_ne]
      · by_cases hi : t = i <;>
          simp [firstAxis, List.ofFn_succ, partialExponent, Finsupp.single_apply, v, slotExponent, hi, eq_comm]
  · intro s u
    have hw : jetWidth r a (slotKind (.inr (t, some s))) = w u := by
      by_cases hs : s = 2 <;> simp [slotKind, hardKind, hs, jetWidth, w, u, chartAxisWeight]
    constructor
    · apply (read (by decide) (secondAxes u v) (.inr (t, some s)) ?_).trans_eq (by rw [hw])
      intro j
      simpa [secondAxes, firstAxis, List.ofFn_succ, u, v] using mixed_hard_exponent s t j
    · apply (read (by decide) (secondAxes v u) (.inr (t, some s)) ?_).trans_eq (by rw [hw])
      intro j
      have hh := mixed_hard_exponent s t j
      simpa [secondAxes, firstAxis, List.ofFn_succ, partialExponent, add_comm, u, v] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
