import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredSlopeValues

/-! On real product coordinates the centered sampled objective is
nonnegative, including after the exact coordinate change. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem affineProjectiveValue_min {n d : ℕ} (F : Form (n+1) (2*d)) (v : Fin n → ℝ) :
    0 ≤ affineProjectiveValue F v - spherePolyMin F.toMvPolynomial := by
  have H := centeredChart_real_nonnegative F v
  rwa [centeredChart,projectiveValue_ofReal,sub_re,ofReal_re,ofReal_re] at H

theorem packFlagProduct_symm_real {h : ℕ} (z : Fin (3+h) → ℂ) (hr : ∀ i, (z i).im = 0) :
    ∃ (v : Fin 2 → ℝ) (w : Fin (1+h) → ℝ), (packFlagProduct h).symm z = (realSlice v,realSlice w) := by
  let v (i : Fin 2) := (z (flagAxisEquiv h (.inl i))).re
  let w (i : Fin (1+h)) := (z (flagAxisEquiv h (.inr ((hardFlagIndex h).symm i)))).re
  refine ⟨v,w,(packFlagProduct h).injective ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext1 i
  obtain ⟨j,rfl⟩ := (flagAxisEquiv h).surjective i
  cases j with
  | inl j => rw [(packFlagProduct_axes ..).1]; exact Complex.ext rfl (hr _)
  | inr j =>
    rw [(packFlagProduct_axes ..).2]
    simpa [w,realSlice] using (Complex.ext rfl (hr (flagAxisEquiv h (.inr j))) :
      z (flagAxisEquiv h (.inr j)) = ((z (flagAxisEquiv h (.inr j))).re : ℂ))

theorem exact_sampled_real_identification {h d : ℕ} (F : Form ((3+h)+1) (2*d))
    (p : Fin (3+h) → ℝ) (U T : ChartFrame (3+h)) {m : ℝ} (hm : 0 ≤ m)
    (I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)) (f : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) → ℂ)
    (hf : ∀ v w, f (realSlice v,realSlice w) =
      ((m * (affineProjectiveValue F (p + U (T (reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h))))) -
        spherePolyMin F.toMvPolynomial) : ℝ) : ℂ))
    (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) (hr : ∀ i, (I (packFlagProduct h z) i).im = 0) :
    let E := packFlagProduct h
    f (E.symm (I (E z))) = sampledExactObjective p U T I m F z ∧ 0 ≤ sampledExactObjective p U T I m F z := by
  intro E
  obtain ⟨v,w,he⟩ := packFlagProduct_symm_real _ hr
  let y := reindexFlag h (Sum.elim v (w ∘ hardFlagIndex h))
  have hy : I (E z) = realSlice y := by
    calc _ = E (E.symm (I (E z))) := (E.apply_symm_apply _).symm
         _ = E (realSlice v,realSlice w) := congrArg E he
         _ = realSlice y := packFlagProduct_real v w
  rw [show E.symm (I (E z)) = _ from he,hf,sampled_exact_objective_real p U T I m F z y hy]
  exact ⟨rfl,Complex.zero_le_real.mpr (mul_nonneg hm (affineProjectiveValue_min ..))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
