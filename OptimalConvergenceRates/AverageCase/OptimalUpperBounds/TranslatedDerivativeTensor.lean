import OptimalConvergenceRates.AverageCase.Kostlan.OrderedTaylorComponents
import Mathlib.Analysis.Calculus.MeanValue

/-! Transporting ordinary coordinate derivatives along the displacement of a flag. -/

noncomputable section

open Finset Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {n : ℕ}

def tensorComponent {k : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin k → Fin n) (x : Fin n → ℝ) :=
  iteratedFDeriv ℝ k f x (fun j ↦ Pi.single (i j) 1)

theorem tensorComponent_segment_deriv {k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (i : Fin k → Fin n) (δ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tensorComponent f i (s • δ))
      (∑ j, tensorComponent f (Fin.cons j i) (t • δ) * δ j) t := by
  let m (j : Fin k) : Fin n → ℝ := Pi.single (i j) 1
  let x := t • δ
  have H := (hf.contDiffAt (x := x)).differentiableAt_iteratedFDeriv (m := k) (by simp)
  have hc := H.continuousMultilinear_apply_const m
  have h := hc.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const δ)
  let L := fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k f y m) x
  have hδ : δ = ∑ j : Fin n, δ j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hL (j : Fin n) : L (Pi.single j 1) = tensorComponent f (Fin.cons j i) x := by
    have hh := H.iteratedFDeriv_succ_apply_left' (m := Fin.cons (Pi.single j 1) m)
    let bvec (a : Fin n) : Fin n → ℝ := Pi.single a 1
    have e : (Fin.cons (bvec j) m : Fin (k+1) → Fin n → ℝ) =
        (fun u ↦ bvec ((Fin.cons j i : Fin (k+1) → Fin n) u)) := by
      funext u
      refine Fin.cases ?_ (fun u ↦ ?_) u <;> rfl
    calc L (Pi.single j 1) = iteratedFDeriv ℝ (k+1) f x (Fin.cons (bvec j) m) := by
           simpa only [Fin.cons_zero,Fin.tail_cons] using hh.symm
         _ = _ := congrArg _ e
  have he : L δ = ∑ j, tensorComponent f (Fin.cons j i) x * δ j := by
    conv_lhs => rw [hδ,map_sum]
    simp [map_smul,hL,smul_eq_mul,mul_comm]
  simpa only [one_smul,he] using (show HasDerivAt (fun s : ℝ ↦ tensorComponent f i (s • δ)) (L δ) t by
    simpa only [one_smul,Function.comp_def,L,tensorComponent,m] using h)

/-- One integration bound on the segment. The absolute value of each direction
coefficient is retained, since the displacement widths depend on the flag. -/
theorem tensorComponent_segment_bound {k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (i : Fin k → Fin n) (δ C : Fin n → ℝ)
    (hC : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ j, |tensorComponent f (Fin.cons j i) (t • δ)| ≤ C j)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |tensorComponent f i (t • δ)| ≤ |tensorComponent f i 0| + ∑ j, C j * |δ j| := by
  let B := ∑ j, C j * |δ j|
  have hB : 0 ≤ B := sum_nonneg (fun j _ ↦ mul_nonneg
    ((abs_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩ j)) (abs_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Set.Icc (0:ℝ) 1) ↦ (tensorComponent_segment_deriv hf i δ s).hasDerivWithinAt)
    (C := B) (fun s hs ↦ (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs) j) (abs_nonneg _)))) t ht
  simp only [zero_smul,sub_zero, Real.norm_eq_abs] at h
  have h' := (abs_sub_abs_le_abs_sub (tensorComponent f i (t • δ)) (tensorComponent f i 0)).trans
    (h.trans (mul_le_of_le_one_right hB ht.2))
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
