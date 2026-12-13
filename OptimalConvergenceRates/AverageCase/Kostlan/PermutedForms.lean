import OptimalConvergenceRates.AverageCase.Kostlan.BombieriWeyl
import OptimalConvergenceRates.AverageCase.Kostlan.Evaluation
import Mathlib.MeasureTheory.Constructions.Pi

/-! Permuting the ambient variables reindexes independent Gaussian coordinates
without changing their variances, supremum norm, or Bombieri--Weyl norm. -/

noncomputable section

open Finset MeasureTheory
namespace OptimalConvergenceRates.AverageCase.Kostlan

def monomialPermutation {n D : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (MonomialIndex n D) where
  toFun a := ⟨a.val ∘ e, (Equiv.sum_comp e (fun i ↦ (a.val i).val)).trans a.property⟩
  invFun a := ⟨a.val ∘ e.symm, (Equiv.sum_comp e.symm (fun i ↦ (a.val i).val)).trans a.property⟩
  left_inv a := by ext i; simp
  right_inv a := by ext i; simp

def permutedForm {n D : ℕ} (e : Equiv.Perm (Fin n)) (G : Form n D) : Form n D :=
  fun a ↦ G ((monomialPermutation e).symm a)

@[simp] theorem variance_monomialPermutation {n D : ℕ} (e : Equiv.Perm (Fin n)) (a : MonomialIndex n D) :
    variance (monomialPermutation e a) = variance a := by
  unfold variance
  congr 1
  exact Equiv.prod_comp e (fun i ↦ (Nat.factorial (a.val i).val : NNReal))

@[simp] theorem permutedForm_bwNorm {n D : ℕ} (e : Equiv.Perm (Fin n)) (G : Form n D) :
    (permutedForm e G).bwNorm = G.bwNorm := by
  unfold Form.bwNorm
  congr 1
  rw [← Equiv.sum_comp (monomialPermutation e) (fun a ↦ (permutedForm e G a)^2 / (variance a:ℝ))]
  simp [permutedForm]

@[simp] theorem permutedForm_norm {n D : ℕ} (e : Equiv.Perm (Fin n)) (G : Form n D) :
    ‖permutedForm e G‖ = ‖G‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i ↦ norm_le_pi_norm G _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa [permutedForm] using norm_le_pi_norm (permutedForm e G) (monomialPermutation e i)

theorem measurePreserving_permutedForm {n D : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (permutedForm e) (law n D) (law n D) := by
  let μ (a : MonomialIndex n D) := ProbabilityTheory.gaussianReal 0 (variance a)
  have H := measurePreserving_piCongrLeft μ (monomialPermutation e)
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : MonomialIndex n D ↦ ℝ) (monomialPermutation e)) = permutedForm e := by
    funext G a
    obtain ⟨b,rfl⟩ := (monomialPermutation e).surjective a
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    simp [permutedForm]
  rw [he] at H
  simpa only [μ,law,variance_monomialPermutation] using H

theorem eval_permutedForm {n D : ℕ} (e : Equiv.Perm (Fin n)) (G : Form n D) (x : Fin n → ℝ) :
    (permutedForm e G).eval x = G.eval (x ∘ e.symm) := by
  rw [Form.eval_eq_sum,Form.eval_eq_sum,← Equiv.sum_comp (monomialPermutation e)]
  apply sum_congr rfl
  intro a _
  simp only [permutedForm,Equiv.symm_apply_apply]
  congr 1
  change (∏ i, x i ^ (a.val (e i)).val) = _
  have H := Equiv.prod_comp e (fun i ↦ (x ∘ e.symm) i ^ (a.val i).val)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using H

end OptimalConvergenceRates.AverageCase.Kostlan
