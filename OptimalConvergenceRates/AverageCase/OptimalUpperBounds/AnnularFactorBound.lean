import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularSpectralFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicLaurentSplit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskFactorOscillation

/-! Uniform control of both Laurent components of an annular spectral factor.
The reflected product transfers the near-constant inner trace into a disk
norm deficit, which bounds the negative Laurent component on a fixed disk. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_factor_bound {a : ℝ} (ha : a ≠ 0) (hs : |a| < 1/2)
    {f : ℂ → ℂ} (hfac : HasAnnularSpectralFactor f |a|) {U b e : ℝ}
    (hU : 0 ≤ U) (hb : 0 ≤ b) (he : 0 < e) (hscale : 8*U*|a| ≤ e)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ U^2)
    (hin : ∀ z : ℂ, ‖z‖ = |a| → ‖f z-(b : ℂ)^2‖ ≤ b*e+e^2) :
    ∃ P N : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧ AnalyticOnNhd ℂ N (closedBall 0 1) ∧
      N 0 = 0 ∧ (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖P z‖ ≤ 2*U ∧ ‖N z‖ ≤ 14*e) ∧
      ∀ z : ℂ, |a| ≤ ‖z‖ → ‖z‖ < 1 → f z =
        (P z+N ((a : ℂ)/z)) * conj (P (conj z)+N ((a : ℂ)/conj z)) := by
  obtain ⟨H,hH,hpair,hmod⟩ := hfac
  have ha₁ : |a| < 1 := hs.trans (by norm_num)
  have han : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hva : ‖(a : ℂ)‖ = |a| := by simp
  have hb' (z : ℂ) (hz : ‖z‖ = |a|) : ‖H z‖ ≤ b+e := by
    have H₀ := norm_le_norm_sub_add (f z) ((b : ℂ)^2)
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hb] at H₀
    have hsq := hmod z (Or.inl hz)
    nlinarith only [H₀,hin z hz,hsq, mul_nonneg hb he.le, norm_nonneg (H z), hb, he]
  have hsub : closedBall (0 : ℂ) 1 \ ball 0 ‖(a : ℂ)‖ ⊆ closedAnnulus |a| 1 := by
    intro z hz
    exact ⟨le_of_not_gt (fun h ↦ hz.2 (mem_ball_zero_iff.mpr (h.trans_eq hva.symm))),
      mem_closedBall_zero_iff.mp hz.1⟩
  have hOut (z : ℂ) (hz : z ∈ sphere 0 1) : ‖H z‖ ≤ U := by
    have hz' : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    nlinarith only [hmod z (Or.inr hz'), hout z hz', norm_nonneg (H z), hU]
  obtain ⟨P,N,hP,hN,h₀,hPb,hid⟩ := conic_laurent_split_at_inner han (hva.trans_lt ha₁) (hH.mono hsub)
    hU (add_nonneg hb he.le) hOut (fun z hz ↦ hb' z (by simpa [mem_sphere] using hz))
  have hId (z : ℂ) (h₁ : |a| ≤ ‖z‖) (h₂ : ‖z‖ < 1) := hid z (hva.trans_le h₁) h₂
  have hdisc : MapsTo P (ball 0 (1/2)) (closedBall (P 0) (4*U)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have h := norm_sub_le (P z) (P 0)
    linarith only [h,hPb z (mem_ball_zero_iff.mp hz).le,hPb 0 (by norm_num)]
  have hosc (z : ℂ) (hz : ‖z‖ = |a|) : ‖P z-P 0‖ ≤ e := by
    have H₀ := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hP.mono (ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1))).differentiableOn)
      hdisc (mem_ball_zero_iff.mpr (hz.trans_lt hs))
    rw [dist_zero_right,dist_eq_norm,hz] at H₀
    linarith only [H₀,hscale]
  let v (z : ℂ) := (a : ℂ)/z
  let G (z : ℂ) := P 0 + N z
  let A (z : ℂ) := H (v z)
  have hv (z : ℂ) (hz : ‖z‖ = 1) : ‖v z‖ = |a| := by simp [v,norm_div,hz]
  have hvc (z : ℂ) : v (conj z) = conj (v z) := by simp [v]
  have hG : AnalyticOnNhd ℂ G (closedBall 0 1) := fun z hz ↦ analyticAt_const.add (hN z hz)
  have hA (z : ℂ) (hz : ‖z‖ = 1) : ‖A z‖ ≤ b+e := hb' _ (hv z hz)
  have hAp (z : ℂ) (hz : ‖z‖ = 1) :
      ‖A z*conj (A (conj z))-(b : ℂ)^2‖ ≤ b*e+e^2 := by
    have H₀ := hv z hz
    have hm : v z ∈ closedAnnulus |a| 1 := ⟨H₀.ge,H₀.trans_le ha₁.le⟩
    simpa only [A, hvc, hpair _ hm] using hin (v z) H₀
  have hclose (z : ℂ) (hz : ‖z‖ = 1) : ‖G z-A z‖ ≤ e := by
    have H₀ := hv z hz
    have hzn := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
    have H := hId (v z) H₀.ge (H₀.trans_lt ha₁)
    rw [show (a : ℂ)/v z = z by dsimp [v]; field_simp] at H
    simpa [G,A,H,norm_sub_rev (P 0)] using hosc _ H₀
  have H := disk_factor_oscillation hb he hG hA hAp hclose
  refine ⟨P,N,hP,hN,h₀,fun z hz ↦ ⟨hPb z hz,by simpa [G,h₀] using H z hz⟩,?_⟩
  intro z h₁ h₂
  have hc : ‖conj z‖ = ‖z‖ := norm_conj z
  rw [← hpair z ⟨h₁,h₂.le⟩,hId z h₁ h₂,hId (conj z) (hc ▸ h₁) (hc ▸ h₂)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
