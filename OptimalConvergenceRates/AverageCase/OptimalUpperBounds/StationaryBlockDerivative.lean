import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PureSoftVariation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The derivative of a hard-stationary minimum in a coefficient direction.
Two minimum inequalities identify the derivative even when the hard
minimizer has been selected separately at each parameter. -/

noncomputable section
open Set Filter Metric Complex
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_value_hasDerivAt {E : Type*} (F A : E → ℝ) (w : ℝ → E) (t₀ : ℝ)
    (hA : ContinuousAt (fun t ↦ A (w t)) t₀)
    (hmin : ∀ᶠ t in 𝓝 t₀, F (w t)+t*A (w t) ≤ F (w t₀)+t*A (w t₀) ∧
      F (w t₀)+t₀*A (w t₀) ≤ F (w t)+t₀*A (w t)) :
    HasDerivAt (fun t ↦ F (w t)+t*A (w t)) (A (w t₀)) t₀ := by
  let g (t : ℝ) := F (w t)+t*A (w t)
  have he : ∀ᶠ t in 𝓝[≠] t₀, min (A (w t₀)) (A (w t)) ≤ slope g t₀ t ∧
      slope g t₀ t ≤ max (A (w t₀)) (A (w t)) := by
    filter_upwards [hmin.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    have hne : t ≠ t₀ := ht'
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hδ := sub_neg.mpr hlt
      refine ⟨(min_le_left ..).trans ((le_div_iff_of_neg hδ).mpr ?_),
        ((div_le_iff_of_neg hδ).mpr ?_).trans (le_max_right ..)⟩ <;> dsimp only [g] <;> linarith only [ht.1,ht.2]
    · have hδ := sub_pos.mpr hgt
      refine ⟨(min_le_right ..).trans ((le_div_iff₀ hδ).mpr ?_),
        ((div_le_iff₀ hδ).mpr ?_).trans (le_max_left ..)⟩ <;> dsimp only [g] <;> linarith only [ht.1,ht.2]
  have h : Tendsto (fun t ↦ A (w t)) (𝓝[≠] t₀) (𝓝 (A (w t₀))) := hA.tendsto.mono_left nhdsWithin_le_nhds
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (he.mono (fun _ H ↦ H.1)) (he.mono (fun _ H ↦ H.2))
  · simpa only [min_self] using (tendsto_const_nhds (x := A (w t₀))).min h
  · simpa only [max_self] using (tendsto_const_nhds (x := A (w t₀))).max h

theorem stationary_pure_block_derivative {h d j : ℕ} (hd : 1 ≤ 2*d) (hj : j ≤ 2*d)
    (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)) {a δ : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0)
    (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ)) (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j)
    (F : Form ((3+h)+1) (2*d)) (v : ℝ → (Fin 2 → ℝ)) (w : ℝ → (Fin (1+h) → ℝ)) (x : Fin 2 → ℝ) (t₀ : ℝ) :
    let E := coordinateFlagFrame (sampledBlockFrame a δ ha hδ N)
    let z (t : ℝ) := packFlagReal (v t) (w t)
    let y (t : ℝ) := E (z t)
    let P (t : ℝ) := p+U (y t)
    let D := rationalDenominator d p U
    let D' := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries _ ℝ)
    let κ := physicalTiltMultiplier d p (U (y t₀))
    let S := (fullProjectiveJet (d := d) p U).symm (pureSoftJet hj A hA)
    let g (t s : ℝ) := affineProjectiveValue (F+t • S) (P s)
    ContinuousAt (fun t ↦ affineProjectiveValue S (P t)) t₀ →
    (∀ᶠ t in 𝓝 t₀, g t t ≤ g t t₀ ∧ g t₀ t₀ ≤ g t₀ t) →
    realSlice (z t₀) + tiltError d (Finset.univ.map (softFlagEmbedding h)) p (complexFrame (E.trans U))
      (realSlice (z t₀)) = realSlice (packFlagReal x (w t₀)) →
    κ^j * deriv (fun t ↦ g t t) t₀ = (δ*a)^j * MvPolynomial.eval x A *
      (MvPolynomial.eval (y t₀) D' / MvPolynomial.eval (y t₀) D) := by
  intro E z y P D D' κ S g hcont hmin hreal
  have he (t s : ℝ) : g t s = affineProjectiveValue F (P s) + t*affineProjectiveValue S (P s) := by
    simp only [g,affineProjectiveValue,map_add,map_smul,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      add_div,mul_div_assoc]
  have hh := stationary_value_hasDerivAt (fun s ↦ affineProjectiveValue F (P s)) (fun s ↦ affineProjectiveValue S (P s))
    id t₀ hcont (by simpa only [he,id_eq] using hmin)
  have he' : (fun t ↦ g t t) = fun t ↦ affineProjectiveValue F (P t) + t*affineProjectiveValue S (P t) := funext fun t ↦ he t t
  simp only [id_eq] at hh
  rw [he',hh.deriv]
  exact pure_soft_variation hd hj p U ha hδ N A hA x (v t₀) (w t₀) hreal

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
