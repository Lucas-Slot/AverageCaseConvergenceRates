import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The volume determinant of a linear substitution on a binary form.
Dehomogenizing at the first coordinate gives the coefficient matrix of
the actual substituted polynomial, including for singular substitutions. -/

noncomputable section
open Finset Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryColumn (j : ℕ) (a b c d : ℝ) (i : Fin (j+1)) : Polynomial ℝ :=
  (C c + C d * X)^i.val * (C a + C b * X)^i.rev.val

def binaryFormChange (j : ℕ) (a b c d : ℝ) : Matrix (Fin (j+1)) (Fin (j+1)) ℝ :=
  fun i k ↦ (binaryColumn j a b c d k).coeff i.val

theorem binaryFormChange_coeff (j : ℕ) (a b c d : ℝ) (q : Fin (j+1) → ℝ) (i : Fin (j+1)) :
    (∑ k, C (q k)*binaryColumn j a b c d k).coeff i.val =
      (binaryFormChange j a b c d).mulVec q i := by
  simp only [finsetSum_coeff,coeff_C_mul,Matrix.mulVec,dotProduct,binaryFormChange]
  exact sum_congr rfl fun _ _ ↦ mul_comm ..

theorem binaryFormChange_det (j : ℕ) (a b c d : ℝ) :
    (binaryFormChange j a b c d).det = (a*d-b*c)^((j+1)*j/2) := by
  let v (i : Fin (j+1)) : ℝ := i.val
  let u (i : Fin (j+1)) := c+d*v i
  let w (i : Fin (j+1)) := a+b*v i
  have hlin (s t : ℝ) : (C s + C t * X).natDegree ≤ 1 := by
    exact (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_mul_le ..).trans (by simp)))
  have hdeg (i : Fin (j+1)) : (binaryColumn j a b c d i).natDegree ≤ j := by
    apply (natDegree_mul_le ..).trans
    have H (s t : ℝ) (k : ℕ) : ((C s+C t*X)^k).natDegree ≤ k :=
      (natDegree_pow_le ..).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right k (hlin s t))
    exact (Nat.add_le_add (H c d _) (H a b _)).trans (by simp [Fin.val_rev]; omega)
  have he : vandermonde v * binaryFormChange j a b c d = projVandermonde u w := by
    ext i k
    change (∑ l : Fin (j+1), (v i)^l.val * (binaryColumn j a b c d k).coeff l.val) =
      (u i)^k.val*(w i)^k.rev.val
    have hsub := Polynomial.supp_subset_range (Nat.lt_succ_of_le (hdeg k))
    have hh := Polynomial.sum_eq_of_subset (p := binaryColumn j a b c d k)
      (fun l (s : ℝ) ↦ s*(v i)^l) (fun l ↦ zero_mul ((v i)^l)) hsub
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ (v i)^l*(binaryColumn j a b c d k).coeff l) (j+1)]
    calc _ = (binaryColumn j a b c d k).eval (v i) := by
               rw [Polynomial.eval,eval₂_eq_sum]
               simp only [RingHom.id_apply]
               rw [hh]
               simp [mul_comm]
         _ = _ := by simp [binaryColumn,u,w]
  have hpow : (∑ i : Fin (j+1), (Ioi i).card) = (j+1)*j/2 := by
    simp only [Fin.card_Ioi]
    have hrev (i : Fin (j+1)) : j+1-1-i.val = i.rev.val := by simp [Fin.val_rev]
    simp_rw [hrev]
    rw [show (∑ i : Fin (j+1), i.rev.val) = ∑ i : Fin (j+1), i.val from
      Equiv.sum_comp Fin.revPerm (fun i ↦ i.val), Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ n) (j+1),Finset.sum_range_id]
    simp
  have hh (i k) : u k*w i-u i*w k = (a*d-b*c)*(v k-v i) := by dsimp [u,w]; ring
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_projVandermonde] at hdet
  simp_rw [hh,Finset.prod_mul_distrib,Finset.prod_const] at hdet
  rw [Finset.prod_pow_eq_pow_sum,hpow,←Matrix.det_vandermonde] at hdet
  have hv : (vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (by
    intro i k hi
    apply Fin.ext
    dsimp only [v] at hi
    exact_mod_cast hi)
  exact mul_left_cancel₀ hv (hdet.trans (mul_comm ..))

open MeasureTheory in
theorem binaryFormChange_volume (j : ℕ) {a b c d : ℝ} (h : a*d-b*c ≠ 0)
    (E : Set (Fin (j+1) → ℝ)) :
    volume ((binaryFormChange j a b c d).mulVec ⁻¹' E) =
      ENNReal.ofReal (|(a*d-b*c)^((j+1)*j/2)|)⁻¹ * volume E := by
  let L := (binaryFormChange j a b c d).toLin'
  have hd : L.det = (a*d-b*c)^((j+1)*j/2) := by
    rw [LinearMap.det_toLin',binaryFormChange_det]
  change volume (L ⁻¹' E) = _
  rw [Measure.addHaar_preimage_linearMap volume (hd ▸ pow_ne_zero _ h),hd,abs_inv]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
