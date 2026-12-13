import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicLaurentSplit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.MetricSpace.Thickening

/-! The zero-free disk factor of a positive analytic trace on the real circle
of the elliptic conic. Positive and negative Laurent parts of a logarithm on
a thin collar give a factor analytic across the entire circle. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_unit_circle_collar {U : Set ℂ} (hU : IsOpen U) (h : sphere (0 : ℂ) 1 ⊆ U) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ closedAnnulus r R ⊆ U := by
  obtain ⟨δ,hδ,hd⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hU h
  let d := min (δ/2) (1/2)
  have hd₀ : 0 < d := lt_min (by positivity) (by norm_num)
  have hd₁ : d ≤ 1/2 := min_le_right ..
  have hdδ : d < δ := (min_le_left .. : d ≤ δ/2).trans_lt (by linarith)
  refine ⟨1-d,1+d,by linarith,by linarith,by linarith,?_⟩
  intro z hz
  have hlo := hz.1
  have hhi := hz.2
  have hn : 0 < ‖z‖ := by linarith
  let w := z/(‖z‖ : ℂ)
  have hw : ‖w‖ = 1 := by simp [w,norm_div,Real.norm_of_nonneg hn.le,hn.ne']
  have he : z-w = ((‖z‖-1 : ℝ) : ℂ)*w := by
    dsimp [w]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne'] <;> ring
  apply hd (mem_thickening_iff.mpr ⟨w,by simpa [mem_sphere] using hw,?_⟩)
  rw [dist_eq_norm,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,hw,mul_one]
  exact ((abs_le.mpr ⟨by linarith,by linarith⟩) : |‖z‖-1| ≤ d).trans_lt hdδ

/-- Extend the real part of an analytic boundary value to the real part of
a holomorphic function on the closed unit disk. -/
theorem elliptic_circle_real_extension (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h (sphere 0 1)) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → (L z).re = (h z).re := by
  obtain ⟨r,R,hr,hr₁,hR₁,hcollar⟩ := elliptic_unit_circle_collar (isOpen_analyticAt ℂ h) hh
  have hR : 0 < R := zero_lt_one.trans hR₁
  let a : ℂ := ((r/R : ℝ) : ℂ)
  have han : ‖a‖ = r/R := by
    change ‖((r/R : ℝ) : ℂ)‖ = r/R
    rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg hr.le hR.le)]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (han.trans_gt (div_pos hr hR))
  have ha₁ : ‖a‖ < 1 := by rw [han,div_lt_one hR]; exact hr₁.trans hR₁
  let f (z : ℂ) := h ((R : ℂ)*z)
  let C := closedBall (0 : ℂ) 1 \ ball 0 ‖a‖
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  have hF : AnalyticOnNhd ℂ f C := by
    intro z hz
    have hu := mem_closedBall_zero_iff.mp hz.1
    have hl := le_of_not_gt (fun hlt ↦ hz.2 (mem_ball_zero_iff.mpr hlt))
    rw [han] at hl
    have hm : (R : ℂ)*z ∈ closedAnnulus r R := by
      change r ≤ ‖(R : ℂ)*z‖ ∧ ‖(R : ℂ)*z‖ ≤ R
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
      exact ⟨by linarith only [(div_le_iff₀ hR).mp hl],mul_le_of_le_one_right hR.le hu⟩
    exact (hcollar hm).comp (analyticAt_const.mul analyticAt_id)
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn hF.continuousOn
  have hb (z : ℂ) (hz : ‖z‖ = 1 ∨ ‖z‖ = ‖a‖) : ‖f z‖ ≤ max 0 M := by
    apply (hM z ⟨mem_closedBall_zero_iff.mpr (hz.elim (·.le) (fun hh ↦ hh.le.trans ha₁.le)),?_⟩).trans (le_max_right ..)
    intro hm
    have ht := mem_ball_zero_iff.mp hm
    rcases hz with hh | hh <;> linarith only [ht,hh,ha₁]
  obtain ⟨P,N,hP,hN,_,_,hsplit⟩ := conic_laurent_split ha₀ ha₁ hF (le_max_left 0 M) (le_max_left 0 M)
    (fun z hz ↦ hb z (Or.inl (by simpa [mem_sphere] using hz)))
    (fun z hz ↦ hb z (Or.inr (by simpa [mem_sphere] using hz)))
  let L (z : ℂ) := P (z/(R : ℂ))+diskReflect N ((r : ℂ)*z)
  refine ⟨L,?_,?_⟩
  · intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    have hPz : ‖z/(R : ℂ)‖ < 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_one hR]
      exact hz'.trans_lt hR₁
    have hNz : ‖conj ((r : ℂ)*z)‖ < 1 := by
      rw [Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hz').trans_lt hr₁
    have hmap : AnalyticAt ℂ (fun w : ℂ ↦ w/(R : ℂ)) z := analyticAt_id.div_const
    have hpos := (hP _ (mem_ball_zero_iff.mpr hPz)).comp (f := fun w : ℂ ↦ w/(R : ℂ)) hmap
    have hneg := (diskReflect_analyticAt (hN _ (mem_ball_zero_iff.mpr hNz))).comp (analyticAt_const.mul analyticAt_id)
    exact hpos.add hneg
  · intro z hz
    have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    have hnorm : ‖z/(R : ℂ)‖ = 1/R := by simp [norm_div,hz,Real.norm_of_nonneg hR.le]
    have harg : a/(z/(R : ℂ)) = (r : ℂ)*conj z := by
      rw [← Complex.inv_eq_conj hz]
      dsimp [a]
      push_cast
      field_simp [hRne,hz₀] <;> ring
    have hh := hsplit (z/(R : ℂ)) (by rw [han,hnorm]; exact div_lt_div_of_pos_right hr₁ hR)
      (by rw [hnorm,div_lt_one hR]; exact hR₁)
    change h ((R : ℂ)*(z/(R : ℂ))) = _ at hh
    rw [show (R : ℂ)*(z/(R : ℂ))=z by field_simp [hRne],harg] at hh
    simpa only [L,diskReflect,map_mul,Complex.conj_ofReal,Complex.conj_re,Complex.add_re]
      using (congrArg Complex.re hh).symm

/-- A trace with a holomorphic principal logarithm near the unit circle has a
zero-free disk factor with its exact squared boundary modulus. -/
theorem elliptic_circle_log_factor (h : ℂ → ℂ)
    (hlog : AnalyticOnNhd ℂ (fun z ↦ Complex.log (h z)) (sphere 0 1))
    (hne : ∀ z : ℂ, ‖z‖ = 1 → h z ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧ (∀ z, G z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖h z‖ := by
  obtain ⟨L,hL,hre⟩ := elliptic_circle_real_extension _ hlog
  refine ⟨fun z ↦ Complex.exp (L z/2), fun z hz ↦ ((hL z hz).div_const).cexp,
    fun _ ↦ Complex.exp_ne_zero _,?_⟩
  intro z hz
  change ‖Complex.exp (L z/2)‖^2=‖h z‖
  rw [Complex.norm_exp,sq,←Real.exp_add,Complex.div_ofNat_re,add_halves,hre z hz,
    Complex.log_re,Real.exp_log (norm_pos_iff.mpr (hne z hz))]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
