import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularLogarithmicDerivative

/-! The argument principle and a quantitative zero count on the closed
annulus. Boundary derivative and lower modulus bounds control the total
number of zeros with multiplicity. -/

noncomputable section

open Set Metric Complex Real MeasureTheory Filter Finset
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_argument_principle {s R : ℝ} (hs : 0 < s) (hR : s < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus s R))
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = R → f z ≠ 0)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedAnnulus s R)
    (hzT : ∀ z ∈ closedAnnulus s R, f z = 0 → z ∈ T) :
    annularLogIntegral f R - annularLogIntegral f s = (2*π*I)*(∑ z ∈ T, analyticOrderNatAt f z : ℕ) := by
  classical
  let C := closedAnnulus s R
  have hw : ‖(s : ℂ)‖ = s := by simp [Real.norm_of_nonneg hs.le]
  have hwC : (s : ℂ) ∈ C := ⟨hw.ge,hw.le.trans hR.le⟩
  generalize hsum : (∑ z ∈ T, analyticOrderNatAt f z) = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hfree : ∀ z ∈ C, f z ≠ 0
    · have hzero : (∑ z ∈ T, analyticOrderNatAt f z) = 0 := by
        apply Finset.sum_eq_zero
        intro z hz
        simp [analyticOrderNatAt,(hf z (hT z hz)).analyticOrderAt_eq_zero.mpr (hfree z (hT z hz))]
      rw [←hsum,hzero,annular_log_integral_eq_of_nonzero hs hR.le hf hfree]
      simp
    push_neg at hfree
    obtain ⟨a,ha,hfa⟩ := hfree
    have haT := hzT a ha hfa
    have ha' : a ∈ openAnnulus s R := ⟨lt_of_le_of_ne ha.1 (fun h ↦ hb a (Or.inl h.symm) hfa),
      lt_of_le_of_ne ha.2 (fun h ↦ hb a (Or.inr h) hfa)⟩
    let g := dslope f a
    have he (z : ℂ) : (z-a)*g z = f z := sub_smul_dslope_of_zero hfa z
    have hg : AnalyticOnNhd ℂ g C := fun z hz ↦ analyticAt_dslope_disk (hf z hz)
    have hgb (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = R) : g z ≠ 0 := fun h ↦ hb z hz (by rw [←he z,h,mul_zero])
    have hgw := hgb (s : ℂ) (Or.inl hw)
    have hfinite (z : ℂ) (hz : z ∈ C) : analyticOrderAt g z ≠ ⊤ := by
      intro h
      exact hgw ((hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isConnected_closedAnnulus hs.le hR.le).isPreconnected hz (analyticOrderAt_eq_top.mp h)) hwC)
    have hord (z : ℂ) (hz : z ∈ T) : analyticOrderNatAt f z = (if z=a then 1 else 0)+analyticOrderNatAt g z := by
      have hh : (fun w : ℂ ↦ w-a)*g = f := funext he
      rw [←hh,analyticOrderNatAt_mul (f := fun w : ℂ ↦ w-a) (g := g)
        (analyticAt_id.sub analyticAt_const) (hg z (hT z hz)) _ (hfinite z (hT z hz))]
      · by_cases H : z=a <;> simp [H,analyticOrderNatAt,analyticOrderAt_id_sub_const_of_ne]
      · by_cases H : z=a <;> simp [H,analyticOrderAt_id_sub_const_of_ne]
    have hn' : 1 + (∑ z ∈ T, analyticOrderNatAt g z) = n := by
      rw [←hsum,Finset.sum_congr rfl hord,Finset.sum_add_distrib]
      simp [haT]
    have hgn (z : ℂ) (hz : z ∈ C) (h : g z = 0) := hzT z hz (by rw [←he z,h,mul_zero])
    have H := ih _ (by omega : (∑ z ∈ T, analyticOrderNatAt g z) < n) hg hgb hgn rfl
    rw [annular_log_integral_remove hs ha' he hg hb,H,←hn',Nat.cast_add,Nat.cast_one]
    ring

/-- The factor 2π cancels between the argument principle and the length
of each circle. -/
theorem annular_zero_count_le {s R δ D : ℝ} (hs : 0 < s) (hR : s < R) (hδ : 0 < δ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedAnnulus s R))
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = R → δ ≤ ‖f z‖ ∧ ‖deriv f z‖ ≤ D)
    (T : Finset ℂ) (hT : ∀ z ∈ T, z ∈ closedAnnulus s R)
    (hzT : ∀ z ∈ closedAnnulus s R, f z = 0 → z ∈ T) :
    (∑ z ∈ T, analyticOrderNatAt f z : ℕ) ≤ (s+R)*(D/δ) := by
  have hne (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = R) := norm_pos_iff.mp (hδ.trans_le (hb z hz).1)
  have he := congrArg norm (annular_argument_principle hs hR hf hne T hT hzT)
  have hnorm : ‖(2*π*I : ℂ)‖ = 2*π := by simp [norm_mul,Real.norm_of_nonneg pi_pos.le]
  rw [norm_mul,hnorm,Complex.norm_natCast] at he
  have hlog (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = R) : ‖logDeriv f z‖ ≤ D/δ := by
    change ‖deriv f z / f z‖ ≤ D/δ
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hb z hz).2) (hb z hz).2 hδ (hb z hz).1
  have hbnd (t : ℝ) (ht : 0 ≤ t) (ht' : t = s ∨ t = R) : ‖annularLogIntegral f t‖ ≤ 2*π*t*(D/δ) :=
    circleIntegral.norm_integral_le_of_norm_le_const ht (fun z hz ↦ hlog z (by
      have hu : ‖z‖ = t := by simpa [mem_sphere] using hz
      exact ht'.imp hu.trans hu.trans))
  have hsum := (norm_sub_le (annularLogIntegral f R) (annularLogIntegral f s)).trans
    (add_le_add (hbnd R (hs.trans hR).le (Or.inr rfl)) (hbnd s hs.le (Or.inl rfl)))
  rw [he] at hsum
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π by positivity)).mp
  linarith only [hsum]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
