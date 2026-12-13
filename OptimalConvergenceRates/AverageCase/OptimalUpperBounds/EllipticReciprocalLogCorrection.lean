import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBoundaryLogNorm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularReflectionSeries

/-! A holomorphic correction on a reciprocal annulus with opposite real
parts at reflected points. It matches the outer boundary data up to a constant. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_reciprocal_log_correction {t : ℝ} (ht : 1 < t) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (closedBall 0 1)) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (closedAnnulus t⁻¹ t) ∧
      (∀ z : ℂ, ellipticCircleReflect Q z = -Q z) ∧
      ∀ z : ℂ, ‖z‖=1 → (Q ((t:ℂ)*z)).re = (G z).re-(G 0).re := by
  let g (z : ℂ) := G z-G 0
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz ↦ (hG z hz).sub analyticAt_const
  have hs : sphere (0:ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  obtain ⟨l,R,_,hl,hR,hcollar⟩ := elliptic_unit_circle_collar (isOpen_analyticAt ℂ g) (hg.mono hs)
  have hext : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro z hz
    by_cases h : ‖z‖ ≤ 1
    · exact hg z (mem_closedBall_zero_iff.mpr h)
    · exact hcollar ⟨hl.le.trans (le_of_not_ge h),mem_closedBall_zero_iff.mp hz⟩
  let q := (t⁻¹)^2
  have ht₀ := zero_lt_one.trans ht
  have hi := inv_pos.mpr ht₀
  have hq : q < 1 := pow_lt_one₀ hi.le ((inv_lt_one₀ ht₀).mpr ht) (by decide)
  let A := annularDiskDilationSum q g
  obtain ⟨hA,hstep⟩ := annular_disk_dilation_sum (sq_nonneg t⁻¹) hq hext (sub_self _)
  let P (z : ℂ) := A (z/(t:ℂ))
  let Q (z : ℂ) := P z-ellipticCircleReflect P z
  have hP (z : ℂ) (hz : ‖z‖ ≤ t) : AnalyticAt ℂ P z := by
    have H : ‖z/(t:ℂ)‖ < R := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg ht₀.le]
      exact ((div_le_one ht₀).mpr hz).trans_lt hR
    exact (hA _ (mem_ball_zero_iff.mpr H)).comp (f := fun z : ℂ ↦ z/t) (analyticAt_id.div_const)
  refine ⟨Q,?_,?_,?_⟩
  · intro z hz
    have hn := hi.trans_le hz.1
    have hh := (inv_le_inv₀ (lt_of_lt_of_le hi hz.1) hi).mpr hz.1
    exact (hP z hz.2).sub (ellipticCircleReflect_analyticAt (norm_pos_iff.mp hn) (hP _ (by simpa using hh)))
  · intro z
    simp [Q,ellipticCircleReflect,diskReflect]
  · intro z hz
    have htz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
    have h₁ : P ((t:ℂ)*z) = A z := by dsimp only [P]; rw [mul_div_cancel_left₀ z htz]
    have h₂ : P ((t⁻¹:ℝ)*z) = A ((q:ℂ)*z) := by
      dsimp only [P,q]
      apply congrArg A
      push_cast
      ring
    have h := congrArg Complex.re (hstep z (hz.le.trans hR.le))
    change (P ((t:ℂ)*z)-ellipticCircleReflect P ((t:ℂ)*z)).re=_
    rw [elliptic_scaled_circle_reflect _ _ hz,Complex.sub_re,Complex.conj_re,h₁,h₂]
    change (A z).re = (g z+A ((q:ℂ)*z)).re at h
    simp only [g,Complex.add_re,Complex.sub_re] at h
    linarith only [h]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
