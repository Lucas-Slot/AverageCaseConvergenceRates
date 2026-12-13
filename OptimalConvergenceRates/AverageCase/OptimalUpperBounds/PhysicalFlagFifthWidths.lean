import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFlagSlotReadout

/-! The original sampled flag windows for the pure lower rows, the mixed
cubic and the diagonal curvature of the middle hard coordinate. -/

noncomputable section

open Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem pure_three_axis_flag_bound {h d : ℕ} (hd : 3 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F : Form ((3+h)+1) (2*d)) {C r a : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hbox : ∀ s : DerivativeSlot h,
      |projectiveTaylorBlock hd p U F (derivativeSlotEmbedding hd s)| ≤ C*jetWidth r a (slotKind s))
    (x y : Fin 4) (h₁ : 1 ≤ x.val+y.val) (h₃ : x.val+y.val ≤ 3) :
    |(fullProjectiveJet p U F).val.coeff (Finsupp.single (softFlagEmbedding h 0) x.val+
        Finsupp.single (softFlagEmbedding h 1) y.val)| ≤ C*r := by
  let s := tripleSoftSlot x y 0 (by simpa using h₁) (by simpa using h₃)
  have he : softOrder s.val=x.val+y.val := by simp [s,tripleSoftSlot,softOrder,Fin.sum_univ_succ]
  have hb := three_axis_flag_bound hd p U F hbox x y 0 (by simpa using h₁) (by simpa using h₃)
  simp only [threeAxisExponent,Fin.val_zero,Finsupp.single_zero,add_zero] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC
  change jetWidth r a (softKind s) ≤ r
  have hz : s.val 2=0 := rfl
  by_cases h : x.val+y.val=1
  · simp only [softKind,he,h,if_true,hz]
    exact (pow_le_pow_of_le_one hr hr₁ (by decide : 1 ≤ 3)).trans_eq (pow_one r)
  · by_cases h' : x.val+y.val=2
    · simp only [softKind,he,h,if_false,h',if_true,hz]
      exact (pow_le_pow_of_le_one hr hr₁ (by decide : 1 ≤ 2)).trans_eq (pow_one r)
    · simp only [softKind,he,h,if_false,h',hz,if_true]
      exact le_rfl

theorem sampled_fifth_flag_widths {h d : ℕ} (hd : 4 ≤ 2*d) (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h))
    (F : Form ((3+h)+1) (2*d)) {C r a : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hbox : ∀ s : DerivativeSlot h,
      |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F (derivativeSlotEmbedding (by omega) s)| ≤ C*jetWidth r a (slotKind s))
    (i : Fin 2) :
    let e := softFlagEmbedding h
    let j := middleHardIndex h
    let b := packedHardAxis h j
    let S := splitSlopeJetBlocks hd e (projectiveTaylorBlock le_rfl p U F)
    let M := splitMixedPair hd e i b (packedHardAxis_outside j) S.2.2
    (∀ k, |S.1 k| ≤ C*r) ∧ (∀ k, binaryJetDegree k ≤ 3 → |S.2.1 k| ≤ C*r) ∧
      |M.1 0| ≤ C*a ∧ |(fullProjectiveJet p U F).val.coeff (Finsupp.single b 2)| ≤ C*a^2 := by
  intro e j b S M
  let J := (fullProjectiveJet p U F).val
  have hd₃ : 3 ≤ 2*d := by omega
  have hfull (v : PoleJetIndex (3+h) (2*d) (2*d)) :
      projectiveTaylorBlock le_rfl p U F v=J.coeff (tangentExponent v.val) :=
    (congrFun (fullProjectiveJet_coordinates F p U) v).symm
  have hsoft := pure_three_axis_flag_bound hd₃ p U F hC hr hr₁ hbox
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    change |projectiveTaylorBlock le_rfl p U F (gradientSlot (by omega) (e k))| ≤ _
    rw [hfull,gradientSlot_exponent]
    fin_cases k
    · have h₀ := hsoft 1 0 (by decide) (by decide)
      simp only [Fin.val_one,Fin.val_zero,Finsupp.single_zero,add_zero] at h₀
      exact h₀
    · have h₀ := hsoft 0 1 (by decide) (by decide)
      simp only [Fin.val_one,Fin.val_zero,Finsupp.single_zero,zero_add] at h₀
      exact h₀
  · intro k hk
    let x := (binaryJetPowers k).1
    let y := (binaryJetPowers k).2
    have hh := (binaryJetDegree_le k).1
    change x+y ≤ 3 at hk
    change 2 ≤ x+y at hh
    change |projectiveTaylorBlock le_rfl p U F (binaryPhysicalSlot hd e k)| ≤ _
    rw [hfull,binaryPhysicalSlot_exponent]
    exact hsoft ⟨x,by omega⟩ ⟨y,by omega⟩ (show 1 ≤ x+y by omega) hk
  · change |projectiveTaylorBlock le_rfl p U F (mixedRemainderSlot hd e i b (packedHardAxis_outside j) 0).val.val| ≤ _
    rw [hfull,mixedRemainderSlot_exponent]
    fin_cases i
    · have h₀ := three_axis_flag_bound hd₃ p U F hbox 2 0 1 (by decide) (by decide)
      change |J.coeff (threeAxisExponent h 2 0 1)| ≤ C*a at h₀
      simp only [threeAxisExponent,Finsupp.single_zero,add_zero] at h₀
      exact h₀
    · have h₀ := three_axis_flag_bound hd₃ p U F hbox 0 2 1 (by decide) (by decide)
      change |J.coeff (threeAxisExponent h 0 2 1)| ≤ C*a at h₀
      simp only [threeAxisExponent,Finsupp.single_zero,zero_add] at h₀
      exact h₀
  · have h₀ := three_axis_flag_bound hd₃ p U F hbox 0 0 2 (by decide) (by decide)
    change |J.coeff (threeAxisExponent h 0 0 2)| ≤ C*a^2 at h₀
    simpa only [threeAxisExponent,Finsupp.single_zero,zero_add] using h₀

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
