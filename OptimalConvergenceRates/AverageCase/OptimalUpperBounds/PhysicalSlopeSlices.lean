import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltJetSlices
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactTiltJets

/-! Splitting off the two physical linear terms of the full projective jet.
Every frozen-complement fiber is an affine family of homogeneous objectives
differing by the two exact soft tilts. -/

noncomputable section
open Set Finset MvPolynomial
open scoped Classical
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def fullTaylorCoordinates {n d : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) :
    Form (n+1) (2*d) ≃ₗ[ℝ] (PoleJetIndex n (2*d) (2*d) → ℝ) :=
  (fullProjectiveJet x U).trans (jetCoordinatesEquiv le_rfl).symm

theorem fullTaylorCoordinates_apply {n d : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) (G : Form (n+1) (2*d)) :
    fullTaylorCoordinates x U G=projectiveTaylorBlock le_rfl x U G := fullProjectiveJet_coordinates G x U

def gradientSlot {n d : ℕ} (hd : 1 ≤ 2*d) : Fin n ↪ PoleJetIndex n (2*d) (2*d) where
  toFun i := partialJetIndex le_rfl [i] (by simpa using hd)
  inj' := by
    intro i j h
    have H := congrArg (fun z : PoleJetIndex n (2*d) (2*d) ↦ tangentExponent z.val) h
    simpa [partialExponent,Finsupp.single_left_inj Nat.one_ne_zero] using H

theorem fullTaylorCoordinates_tilt {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n) (i : Fin n) :
    fullTaylorCoordinates x U (tiltObjective hd x U i) = Pi.single (gradientSlot hd i) 1 := by
  funext j
  change ((jetCoordinatesEquiv le_rfl).symm (fullProjectiveJet x U ((fullProjectiveJet x U).symm _))) j=_
  rw [LinearEquiv.apply_symm_apply]
  change (X i : MvPolynomial (Fin n) ℝ).coeff (tangentExponent j.val)=_
  have hi : tangentExponent (gradientSlot hd i).val = Finsupp.single i 1 := by
    change tangentExponent (partialJetIndex le_rfl [i] (by simpa using hd)).val=Finsupp.single i 1
    simp [partialExponent]
  by_cases hj : j=gradientSlot hd i
  · subst j
    simp [hi]
  · have hh : tangentExponent j.val ≠ Finsupp.single i 1 := by
      intro he
      exact hj (Subtype.ext (tangentExponent_injective _ _ (he.trans hi.symm)))
    simp [coeff_X',Pi.single_apply,hj,Ne.symm hj,hh,Ne.symm hh]

def slopeComplement {n d : ℕ} (hd : 1 ≤ 2*d) (j : Fin 2 ↪ Fin n) :=
  {u : PoleJetIndex n (2*d) (2*d) // u ∉ range (j.trans (gradientSlot hd))}

noncomputable instance {n d : ℕ} (hd : 1 ≤ 2*d) (j : Fin 2 ↪ Fin n) :
    Fintype (slopeComplement hd j) := by unfold slopeComplement; infer_instance

def slopeIndexEquiv {n d : ℕ} (hd : 1 ≤ 2*d) (j : Fin 2 ↪ Fin n) :
    Fin 2 ⊕ slopeComplement hd j ≃ PoleJetIndex n (2*d) (2*d) :=
  let e := j.trans (gradientSlot hd)
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ range e))

theorem splitTiltJet_apply {I J : Type*} [Fintype I] [Fintype J] (e : Fin 2 ⊕ J ≃ I) (z : I → ℝ) :
    (∀ i, (splitTiltJet e z).1 i=z (e (.inl i))) ∧ (∀ j, (splitTiltJet e z).2 j=z (e (.inr j))) := by
  constructor <;> intro i <;> rfl

theorem frozen_slopes_variation {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (j : Fin 2 ↪ Fin n) (G H : Form (n+1) (2*d)) :
    let S (F : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl x U F)
    (S G).2=(S H).2 →
      G=H+∑ i : Fin 2, ((S G).1 i-(S H).1 i) • tiltObjective hd x U (j i) := by
  intro S hs
  let L := fullTaylorCoordinates (d := d) x U
  let e := slopeIndexEquiv hd j
  have he (F : Form (n+1) (2*d)) : S F=splitTiltJet e (L F) := by rw [fullTaylorCoordinates_apply]
  have hu (i : Fin 2) : e (.inl i) = gradientSlot hd (j i) := rfl
  apply L.injective
  simp only [map_add,map_sum,map_smul,SetLike.val_smul]
  funext a
  obtain ⟨i,rfl⟩ := e.surjective a
  change L G (e i)=L H (e i)+(∑ k : Fin 2, ((S G).1 k-(S H).1 k) • L (tiltObjective hd x U (j k))) (e i)
  simp only [Pi.smul_apply,Finset.sum_apply,fullTaylorCoordinates_tilt,L,smul_eq_mul,← hu]
  cases i with
  | inl i =>
    have hG := (splitTiltJet_apply e (L G)).1 i
    have hH := (splitTiltJet_apply e (L H)).1 i
    rw [← he G] at hG
    rw [← he H] at hH
    simp [Pi.single_apply,e.injective.eq_iff,← hG,← hH,L]
  | inr i =>
    have h := congrFun hs i
    rw [he G,he H,(splitTiltJet_apply e (L G)).2,(splitTiltJet_apply e (L H)).2] at h
    simpa [Pi.single_apply,e.injective.eq_iff,L] using h

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
