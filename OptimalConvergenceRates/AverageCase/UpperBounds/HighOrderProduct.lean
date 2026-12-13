import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.Radial

/-! Pointwise product and fixed-projection derivative bounds at arbitrary finite order. -/

open Finset Set Filter
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open QuarticConvergence

theorem norm_iteratedFDeriv_mul_le_of_contDiffAt_order {m r : ℕ}
    {f g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : ContDiffAt ℝ r f x) (hg : ContDiffAt ℝ r g x) :
    ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (r - i) g x‖ := by
  obtain ⟨uf, huf, hfOn⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ug, hug, hgOn⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨s, hs_sub, hs_open, hxs⟩ := mem_nhds_iff.mp (Filter.inter_mem huf hug)
  have hfs : ContDiffOn ℝ r f s := hfOn.mono (hs_sub.trans inter_subset_left)
  have hgs : ContDiffOn ℝ r g s := hgOn.mono (hs_sub.trans inter_subset_right)
  have hsu : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
  have hbound := norm_iteratedFDerivWithin_mul_le hfs hgs hsu hxs le_rfl
  have hfg : ContDiffAt ℝ r (fun y => f y * g y) x := hf.mul hg
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hsu hfg hxs] at hbound
  calc
    ‖iteratedFDeriv ℝ r (fun y => f y * g y) x‖ ≤
        ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i f s x‖ *
            ‖iteratedFDerivWithin ℝ (r - i) g s x‖ := hbound
    _ = ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (r - i) g x‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ r := Finset.mem_range_succ_iff.mp hi
      have hni_le : r - i ≤ r := Nat.sub_le r i
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hsu
          (hf.of_le (by exact_mod_cast hi_le)) hxs,
        iteratedFDerivWithin_eq_iteratedFDeriv hsu
          (hg.of_le (by exact_mod_cast hni_le)) hxs]

theorem norm_iteratedFDeriv_smul_proj_le_order {n m : ℕ} (i : Fin n)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : ContDiffAt ℝ m f x) :
    ‖iteratedFDeriv ℝ m (fun y ↦ f y •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ := by
  let L : ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSpanSingleton ℝ
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  have hL : ‖L‖ ≤ 1 := by
    simpa [L] using norm_continuousLinearMap_proj_le_one i
  change ‖iteratedFDeriv ℝ m (L ∘ f) x‖ ≤ _
  calc
    ‖iteratedFDeriv ℝ m (L ∘ f) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m f x‖ :=
      L.norm_iteratedFDeriv_comp_left hf le_rfl
    _ ≤ 1 * ‖iteratedFDeriv ℝ m f x‖ :=
      mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

end OptimalConvergenceRates.AverageCase.UpperBounds
