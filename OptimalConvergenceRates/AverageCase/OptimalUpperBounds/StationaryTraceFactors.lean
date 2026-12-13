import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularRadiusChoice
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularWienerSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryTraceTaylor

/-! Wiener factors of the actual stationary conic trace. The radii are
chosen inside a fixed interval; the vertical norms retain the neck factor. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerConicTrace (E : BidiskWiener) (a : ℝ) (z : ℂ) := wienerEval E (z,-(a : ℂ)/z)

theorem wienerConicTrace_analytic (E : BidiskWiener) (a : ℝ) :
    AnalyticOnNhd ℂ (wienerConicTrace E a) (openAnnulus |a| 1) := by
  intro z hz
  have hn := (abs_nonneg a).trans_lt hz.1
  have hdiv : ‖-(a : ℂ)/z‖ < 1 := by simpa [norm_div,div_lt_one hn] using hz.1
  have hp : (z,-(a : ℂ)/z) ∈ ball (0 : ℂ × ℂ) 1 :=
    mem_ball_zero_iff.mpr (max_lt hz.2 hdiv)
  have hmap : AnalyticAt ℂ (fun w : ℂ ↦ (w,-(a : ℂ)/w)) z :=
    analyticAt_id.prod (analyticAt_const.div analyticAt_id (norm_pos_iff.mp hn))
  exact AnalyticAt.comp (f := fun w : ℂ ↦ (w,-(a : ℂ)/w)) (wienerEval_analytic E _ hp) hmap

theorem wienerConicTrace_reflect (E : BidiskWiener) (a : ℝ) (z : ℂ) :
    wienerConicTrace E a (conj z) = conj (wienerConicTrace E a z) := by
  simpa only [wienerConicTrace,map_div₀,map_neg,conj_ofReal] using wienerEval_conj E z (-(a : ℂ)/z)

theorem stationary_trace_factors (E P B : BidiskWiener) {a γ η : ℝ} (ha : a ≠ 0)
    (hs : |a| < 1/8) (hγ : 0 < γ) (hη : 0 ≤ η) (hsmall : 2*(‖P‖+‖B‖)+η^2 ≤ γ^2)
    (hreal : ∀ t : ℝ, |a| < |t| → |t| < 1 → 0 ≤ (wienerConicTrace E a t).re)
    (htrace : ∀ z ∈ openAnnulus |a| 1,
      ‖wienerConicTrace E a z-(wienerEval P (z,0)+z*wienerEval B (z/4,0))‖ ≤ η^2) :
    ∃ ρ ∈ Ioo (1/2 : ℝ) (3/4), ∃ A₀ A₁ N₀ N₁ : BidiskWiener,
      ‖A₀‖ ≤ 4*γ ∧ ‖A₁‖ ≤ 4*γ ∧ ‖N₀‖ ≤ 28*(32*γ*|a|+4*η) ∧ ‖N₁‖ ≤ 28*(32*γ*|a|+4*η) ∧
      ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x*y = -16*(a : ℂ)/(ρ : ℂ)^2 →
        wienerEval E ((ρ : ℂ)*(x/4),(ρ : ℂ)*(y/4)) =
          (wienerEval A₀ (x,0)+wienerEval N₀ (0,y))^2 +
          (wienerEval A₁ (x,0)+wienerEval N₁ (0,y))^2 := by
  let f := wienerConicTrace E a
  have hs₀ := abs_pos.mpr ha
  have hn (t : ℝ) (ht : (t : ℂ) ∈ openAnnulus |a| 1) : 0 ≤ f t := by
    have hu : f t = conj (f t) := by simpa only [conj_ofReal] using wienerConicTrace_reflect E a (t : ℂ)
    exact Complex.nonneg_iff.mpr ⟨hreal t (by simpa using ht.1) (by simpa using ht.2),
      (conj_eq_iff_im.mp hu.symm).symm⟩
  obtain ⟨ρ,hρ,hfac⟩ := annular_spectral_radius hs₀ hs (wienerConicTrace_analytic E a)
    (fun z _ ↦ wienerConicTrace_reflect E a z) hn
  have hρ₀ : 0 < ρ := by linarith only [hρ.1]
  have hρ₁ : ρ < 1 := by linarith only [hρ.2]
  have hρ₂ : 1/4 < ρ^2 := by nlinarith only [hρ.1,sq_nonneg (ρ-1/2)]
  let d := -a/ρ^2
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero _ hρ₀.ne')
  have habs : |d| = |a|/ρ^2 := by simp [d,abs_div,abs_of_pos hρ₀]
  have hd₄ : |d| ≤ 4*|a| := by
    rw [habs,div_le_iff₀ (sq_pos_of_pos hρ₀)]
    nlinarith only [mul_le_mul_of_nonneg_left hρ₂.le hs₀.le]
  have hmap (z : ℂ) (h₁ : |d| ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1) : (ρ : ℂ)*z ∈ openAnnulus |a| 1 := by
    rw [habs,div_le_iff₀ (sq_pos_of_pos hρ₀)] at h₁
    have hl : 0 < ‖z‖ := (abs_pos.mpr hd).trans_le (habs ▸ (div_le_iff₀ (sq_pos_of_pos hρ₀)).mpr h₁)
    change |a| < ‖(ρ : ℂ)*z‖ ∧ ‖(ρ : ℂ)*z‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ₀.le]
    refine ⟨?_,(mul_le_of_le_one_right hρ₀.le h₂).trans_lt hρ₁⟩
    nlinarith only [h₁,mul_pos hl (mul_pos hρ₀ (sub_pos.mpr hρ₁))]
  have hfAC : HasAnnularSpectralFactor (fun z ↦ f ((ρ : ℂ)*z)) |d| := habs ▸ hfac
  let m := P (0,0)
  let L := ρ*(P (1,0)+B (0,0))
  obtain ⟨hL,hTaylor⟩ := stationary_horizontal_taylor P B hρ₀.le hρ₁.le
  obtain ⟨A₀,A₁,N₀,N₁,hA₀,hA₁,hN₀,hN₁,H⟩ := annular_wiener_squares hd
    (show |d| < 1/2 by linarith only [hd₄,hs]) hfAC (m := m) (L := L) hγ hη
    (hL.trans (by linarith only [hsmall,norm_nonneg P,norm_nonneg B,sq_nonneg η])) (by
      intro z hz
      let x : ℂ := ρ*z
      have hx := hmap z (hz ▸ (by linarith only [hd₄,hs] : |d| ≤ 1)) hz.le
      have hx' : ‖x/4‖ ≤ 1 := by rw [norm_div]; norm_num; linarith only [hx.2]
      have hB := (norm_mul x (wienerEval B (x/4,0))).le.trans (mul_le_mul hx.2.le
        (wienerEval_norm B (max_le hx' (by simp))) (norm_nonneg _) zero_le_one)
      have h := (norm_add_le ..).trans (add_le_add (wienerEval_norm P (z := (x,0)) (max_le hx.2.le (by simp))) hB)
      linarith only [norm_le_norm_sub_add (f x) (wienerEval P (x,0)+x*wienerEval B (x/4,0)),
        h,htrace x hx,hsmall,norm_nonneg P,norm_nonneg B])
    (by
      intro t ht ht'
      have h := hmap (t : ℂ) (by simpa using ht) (by simpa using ht'.trans (by norm_num : (1/2 : ℝ) < 1).le)
      simpa only [← Complex.ofReal_mul] using hreal (ρ*t) (by simpa [← Complex.ofReal_mul] using h.1)
        (by simpa [← Complex.ofReal_mul] using h.2))
    (by
      intro z h₁ h₂
      let x : ℂ := ρ*z
      have hx := hmap z h₁ (h₂.trans (by norm_num))
      have ht := hTaylor z h₂
      have hD := htrace x hx
      change ‖f x-((m : ℂ)+(L : ℂ)*z)‖ ≤ _
      calc
        _ ≤ ‖f x-(wienerEval P (x,0)+x*wienerEval B (x/4,0))‖+
            ‖(wienerEval P (x,0)+x*wienerEval B (x/4,0))-((m : ℂ)+(L : ℂ)*z)‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ _ := by nlinarith only [hD,ht,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖z‖),
              mul_nonneg (sq_nonneg η) (sq_nonneg ‖z‖)])
  have hNN : 28*(8*γ*|d|+4*η) ≤ 28*(32*γ*|a|+4*η) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd₄ hγ.le]
  refine ⟨ρ,hρ,A₀,A₁,N₀,N₁,hA₀,hA₁,hN₀.trans hNN,hN₁.trans hNN,?_⟩
  intro x y hx hy he
  have hd' : 16*(d : ℂ) = -16*(a : ℂ)/(ρ : ℂ)^2 := by dsimp [d]; push_cast; ring
  have hxy := he.trans hd'.symm
  have hp : ((ρ : ℂ)*(x/4))*((ρ : ℂ)*(y/4)) = -(a : ℂ) := by
    have hh := (eq_div_iff (pow_ne_zero 2 (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ₀.ne'))).mp he
    linear_combination hh/16
  have hne : (ρ : ℂ)*(x/4) ≠ 0 := by intro h; rw [h,zero_mul] at hp; exact ha (by exact_mod_cast (neg_eq_zero.mp hp.symm))
  have hv : -(a : ℂ)/((ρ : ℂ)*(x/4)) = (ρ : ℂ)*(y/4) := (div_eq_iff hne).mpr (by rw [mul_comm]; exact hp.symm)
  simpa only [f,wienerConicTrace,hv] using H x y hx hy hxy

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
