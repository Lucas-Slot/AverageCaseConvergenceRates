import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedPhysicalSlots

/-! Reconstruction of the full sampled Taylor polynomial after fixing all
coordinates except the pure soft slots and the selected mixed cubic and fourth. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def softFlagPolynomial (g : Fin 2 → ℝ) (q : Fin 12 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  (∑ i, C (g i)*X i)+∑ k, C (q k)*rawBinaryPolynomial k

theorem softFlagPolynomial_degree (g : Fin 2 → ℝ) (q : Fin 12 → ℝ) : (softFlagPolynomial g q).totalDegree ≤ 4 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    simpa only [totalDegree_C,zero_add] using
      (rawBinaryPolynomial_homogeneous i).totalDegree_le.trans (binaryJetDegree_le i).2

def mixedSlicePolynomial {n : ℕ} (e : Fin 2 ↪ Fin n) (i : Fin 2) (b : Fin n)
    (J : MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin 2) ℝ) (a c : ℝ) :=
  J+rename e Q+C a*(X (e i)^2*X b)+C c*(X (e i)^3*X b)

def mixedComplementPolynomial {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2) (b : Fin n)
    (hb : b ∉ Set.range e) (z : mixedPairComplement hd e i b hb → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k, monomial (tangentExponent k.val.val.val.val) (z k)

theorem split_jet_polynomial {n d : ℕ} (hd : 4 ≤ 2*d) (e : Fin 2 ↪ Fin n) (i : Fin 2) (b : Fin n)
    (hb : b ∉ Set.range e) (v : PoleJetIndex n (2*d) (2*d) → ℝ) :
    let S := splitSlopeJetBlocks hd e v
    let M := splitMixedPair hd e i b hb S.2.2
    jetPolynomial v=mixedSlicePolynomial e i b (mixedComplementPolynomial hd e i b hb M.2)
      (softFlagPolynomial (fun j ↦ S.1 j) S.2.1) (M.1 0) (M.1 1) := by
  intro S M
  let E := slopeIndexEquiv (by omega : 1 ≤ 2*d) e
  let B := remainingIndexEquiv hd e
  let A := mixedPairIndexEquiv hd e i b hb
  let term (j : PoleJetIndex n (2*d) (2*d)) := monomial (tangentExponent j.val) (v j)
  have he (j : Fin 2) : term (E (.inl j))=C (S.1 j)*X (e j) := by
    change monomial (tangentExponent (gradientSlot (by omega : 1 ≤ 2*d) (e j)).val) (S.1 j)=_
    rw [gradientSlot_exponent]
    simp [X,C_mul_monomial]
  have hq (j : Fin 12) : term (E (.inr (B (.inl j))))=C (S.2.1 j)*rename e (rawBinaryPolynomial j) := by
    change monomial (tangentExponent (binaryPhysicalSlot hd e j).val) (S.2.1 j)=_
    rw [binaryPhysicalSlot_exponent]
    simp only [rawBinaryPolynomial,map_mul,map_pow,rename_X]
    simp only [X_pow_eq_monomial,monomial_mul_monomial,C_mul_monomial,mul_one,one_mul]
    rfl
  have hm (j : Fin 2) : term (E (.inr (B (.inr (A (.inl j))))))=C (M.1 j)*(X (e i)^(2+j.val)*X b) := by
    change monomial (tangentExponent (mixedRemainderSlot hd e i b hb j).val.val.val) (M.1 j)=_
    rw [mixedRemainderSlot_exponent]
    rw [←mul_assoc,C_mul_X_pow_eq_monomial,show (X b : MvPolynomial (Fin n) ℝ)=monomial (Finsupp.single b 1) 1 from rfl,monomial_mul_monomial,mul_one]
    rfl
  change (∑ j, term j)=_
  rw [←E.sum_comp term,Fintype.sum_sum_type,←B.sum_comp (fun j ↦ term (E (.inr j))),Fintype.sum_sum_type,
    ←A.sum_comp (fun j ↦ term (E (.inr (B (.inr j))))),Fintype.sum_sum_type]
  simp only [he,hq,hm,mixedSlicePolynomial,softFlagPolynomial,map_add,map_sum,map_mul,rename_X,rename_C]
  rw [Fin.sum_univ_two (fun j ↦ C (M.1 j)*(X (e i)^(2+j.val)*X b))]
  change _+(_+((C (M.1 0)*(X (e i)^2*X b)+C (M.1 1)*(X (e i)^3*X b))+
    mixedComplementPolynomial hd e i b hb M.2))=_
  abel

theorem sampled_jet_polynomial_split {n d : ℕ} (hd : 4 ≤ 2*d) (p : Fin n → ℝ) (U : ChartFrame n)
    (F : Form (n+1) (2*d)) (e : Fin 2 ↪ Fin n) (i : Fin 2) (b : Fin n) (hb : b ∉ Set.range e) :
    let S := splitSlopeJetBlocks hd e (projectiveTaylorBlock le_rfl p U F)
    let M := splitMixedPair hd e i b hb S.2.2
    (fullProjectiveJet p U F).val=mixedSlicePolynomial e i b (mixedComplementPolynomial hd e i b hb M.2)
      (softFlagPolynomial (fun j ↦ S.1 j) S.2.1) (M.1 0) (M.1 1) := by
  have he := congrArg (jetCoordinatesEquiv (le_rfl : 2*d ≤ 2*d)) (fullProjectiveJet_coordinates F p U)
  rw [LinearEquiv.apply_symm_apply] at he
  exact (congrArg Subtype.val he).trans (split_jet_polynomial hd e i b hb _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
