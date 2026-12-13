import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! Division by a conjugate pair of zeros on a real-symmetric open set.
A real zero is removed twice by the real minimum test. The residual stays
nonnegative on every component of the real slice. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem remove_real_conjugate_pair {U : Set ℂ} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, conj z ∈ U) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hs : ∀ z ∈ U, f (conj z) = conj (f z)) (hn : ∀ x : ℝ, (x : ℂ) ∈ U → 0 ≤ f x)
    {a : ℂ} (ha : a ∈ U) (hz : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, g (conj z) = conj (g z)) ∧
      (∀ x : ℝ, (x : ℂ) ∈ U → 0 ≤ g x) ∧
      ∀ z : ℂ, (z-a)*(z-conj a)*g z = f z := by
  let f₁ := dslope f a
  have he₁ (z : ℂ) : (z-a)*f₁ z = f z := sub_smul_dslope_of_zero hz z
  have hz₁ : f₁ (conj a) = 0 := by
    by_cases hac : conj a = a
    · have hreal := conj_eq_iff_re.mp hac
      have hm : ∀ᶠ t : ℝ in 𝓝 a.re, 0 ≤ f t := by
        filter_upwards [(continuous_ofReal.tendsto a.re) (hU.mem_nhds (hreal ▸ ha))] with t ht
        exact hn t ht
      have hd := deriv_zero_of_nonneg_real_neighborhood (hreal ▸ hf a ha) hm (hreal ▸ hz)
      simpa [f₁,hac,dslope_same,hreal] using hd
    · have he := he₁ (conj a)
      rw [hs a ha,hz,map_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hac)
  let g := dslope f₁ (conj a)
  have he (z : ℂ) : (z-a)*(z-conj a)*g z = f z := by
    have H : (z-conj a)*g z = f₁ z := sub_smul_dslope_of_zero hz₁ z
    rw [mul_assoc, H, he₁]
  have hg : AnalyticOnNhd ℂ g U := fun z hz ↦ analyticAt_dslope_disk (analyticAt_dslope_disk (hf z hz))
  have hs' (z : ℂ) (hz : z ∈ U) : g (conj z) = conj (g z) := by
    have h₁ := ((hg _ (hUc z hz)).continuousAt.comp continuous_conj.continuousAt).tendsto
    have h₂ := (continuous_conj.continuousAt.comp (hg z hz).continuousAt).tendsto
    apply tendsto_nhds_unique_of_eventuallyEq (h₁.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      (h₂.mono_left nhdsWithin_le_nhds)
    have hne (b : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ≠ b :=
      (nhdsNE_le_cofinite z) (eventually_cofinite_ne b)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz), hne a, hne (conj a)] with w hw ha hb
    have H := congrArg (conj : ℂ → ℂ) (he w)
    simp only [map_mul,map_sub,conj_conj,← hs w hw,← he (conj w)] at H
    change g (conj w) = conj (g w)
    apply mul_left_cancel₀ (a := (conj w-a)*(conj w-conj a))
    · exact mul_ne_zero (sub_ne_zero.mpr (fun e ↦ hb (by simpa using congrArg (conj : ℂ → ℂ) e)))
        (sub_ne_zero.mpr (fun e ↦ ha (by simpa using congrArg (conj : ℂ → ℂ) e)))
    · simpa only [mul_comm (conj w-a) (conj w-conj a)] using H.symm
  refine ⟨g,hg,hs',?_,he⟩
  intro x hx
  have him : (g x).im = 0 := conj_eq_iff_im.mp (by simpa using (hs' _ hx).symm)
  refine Complex.nonneg_iff.mpr ⟨?_,him.symm⟩
  have hc : Tendsto (fun t : ℝ ↦ (g t).re) (𝓝[≠] x) (𝓝 (g x).re) :=
    ((continuous_re.continuousAt.comp ((hg _ hx).continuousAt.comp continuous_ofReal.continuousAt)).tendsto).mono_left
      nhdsWithin_le_nhds
  apply ge_of_tendsto hc
  have hne : ∀ᶠ t in 𝓝[≠] x, t ≠ a.re := (nhdsNE_le_cofinite x) (eventually_cofinite_ne a.re)
  filter_upwards [hne, mem_nhdsWithin_of_mem_nhds ((continuous_ofReal.tendsto x) (hU.mem_nhds hx))] with t ht hu
  have hpos : 0 < ‖(t : ℂ)-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e ↦ ht (congrArg Complex.re e))))
  have hfac : (t : ℂ)-conj a = conj ((t : ℂ)-a) := by simp
  have H := congrArg Complex.re (he (t : ℂ))
  rw [hfac, Complex.mul_conj'] at H
  simp only [← Complex.ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at H
  exact nonneg_of_mul_nonneg_right (H.symm ▸ (Complex.nonneg_iff.mp (hn t hu)).1) hpos

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
