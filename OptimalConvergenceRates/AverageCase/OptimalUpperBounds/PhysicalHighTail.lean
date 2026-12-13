import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaledTaylorSeries
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinGradient

/-! Extracting the physical quintic leaves an error quadratic in the
scale ratio, for both the function and its two Wiener derivatives. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_shifted_tail (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8) (m : ℕ) :
    ‖∑' j, scaledTaylorTerm p T (j+(m+4))‖ ≤ 2*4^(m+4)*P.K*(T/P.L)^m := by
  let t := T/(P.L : ℝ)
  let d (j : ℕ) := scaledTaylorTerm p T (j+(m+4))
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have ht : 0 < t := div_pos hT hL
  have hK := P.bound_nonneg
  have hh (j : ℕ) : ‖d j‖ ≤ (4^(m+4)*P.K*t^m)*(1/2 : ℝ)^j := by
    let k := j+(m+4)
    have H := scaledTaylorTerm_bound p hT k (by positivity) (realBinaryRow_outer P hp k)
    have hc : (k+1 : ℝ) ≤ 2^k := by exact_mod_cast k.lt_two_pow_self
    have hc' : (k+1 : ℝ)^2 ≤ (4 : ℝ)^k := by
      rw [show (4 : ℝ)^k=((2 : ℝ)^k)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hc _
    have he : T^k/T^4*(P.K*(P.L : ℝ)^4*(1/(P.L : ℝ))^k)=P.K*t^(j+m) := by
      dsimp only [k,t]
      simp only [pow_add,div_pow,one_pow]
      field_simp [hL.ne',hT.ne'] <;> ring
    rw [he] at H
    apply H.trans
    calc _ ≤ (4 : ℝ)^k*(P.K*t^(j+m)) := mul_le_mul_of_nonneg_right hc' (by positivity)
         _ = (4^(m+4)*P.K*t^m)*(4*t)^j := by dsimp only [k]; simp only [pow_add,mul_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 4*t ≤ 1/2) _) (by positivity)
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left
    (4^(m+4)*P.K*t^m)
  exact (tsum_of_norm_bounded hs hh).trans_eq (by dsimp only [t]; ring)

theorem physical_high_tail (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8) :
    ‖tailTaylorPart p T-scaledTaylorTerm p T 5‖ ≤ 8192*P.K*(T/P.L)^2 := by
  have hsplit := (tailTaylorPart_estimate P hp hT hTL).1.of_norm.tsum_eq_zero_add
  have hsum : tailTaylorPart p T=scaledTaylorTerm p T 5+∑' j, scaledTaylorTerm p T (j+6) := hsplit
  rw [hsum,add_sub_cancel_left]
  convert physical_shifted_tail P hp hT hTL 2 using 1 <;> norm_num

theorem thin_bound_of_uniform {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    {D : ℝ} (hD : 0 ≤ D) (G : WienerFlowState)
    (h : ‖G‖ ≤ D*min ((r:ℝ)^2) ((t:ℝ)^2)) :
    thinSize r t G.1 ≤ 3*D ∧ ThinGradientBound r t G.2 (2*D) := by
  have h₀ : ‖G‖ ≤ D := h.trans (mul_le_of_le_one_right hD ((min_le_left ..).trans (pow_le_one₀ hr.le r.property.2)))
  have hb (Z : BidiskWiener) (hz : ‖Z‖ ≤ ‖G‖) :
      ‖wienerThin true r Z‖ ≤ D*(r:ℝ)^2 ∧ ‖wienerThin false t Z‖ ≤ D*(t:ℝ)^2 := by
    have H (e p) : ‖wienerThin e p Z‖ ≤ D*min ((r:ℝ)^2) ((t:ℝ)^2) :=
      (((wienerThin e p).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerThin_norm e p))).trans (hz.trans h)
    exact ⟨(H ..).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hD),(H ..).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hD)⟩
  have hG := hb G.1 (le_max_left ..)
  have h₁ : ‖G.2.1‖ ≤ ‖G‖ := (le_max_left ..).trans (le_max_right ..)
  have h₂ : ‖G.2.2‖ ≤ ‖G‖ := (le_max_right ..).trans (le_max_right ..)
  have hr₂ : (r:ℝ)^2 ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one hr.le r.property.2 (by decide : 1 ≤ 2)
  have ht₂ : (t:ℝ)^2 ≤ t := by simpa only [pow_one] using pow_le_pow_of_le_one ht.le t.property.2 (by decide : 1 ≤ 2)
  refine ⟨?_,⟨by linarith only [h₁,h₂,h₀],?_,?_,?_,?_⟩⟩
  · have H (x : ℝ) (hx : 0 < x) (Y : ℝ) (hy : Y ≤ D*x^2) : (x^2)⁻¹*Y ≤ D := by
      rw [← div_eq_inv_mul,div_le_iff₀ (pow_pos hx _)]; exact hy
    dsimp only [thinSize]
    exact (add_le_add (add_le_add ((le_max_left .. : ‖G.1‖ ≤ ‖G‖).trans h₀) (H _ hr _ hG.1)) (H _ ht _ hG.2)).trans_eq (by ring)
  · nlinarith only [(hb G.2.1 h₁).1,mul_nonneg hD (sq_nonneg (r:ℝ))]
  · nlinarith only [(hb G.2.2 h₂).1,mul_le_mul_of_nonneg_left hr₂ hD,mul_nonneg hD hr.le]
  · nlinarith only [(hb G.2.1 h₁).2,mul_le_mul_of_nonneg_left ht₂ hD,mul_nonneg hD ht.le]
  · nlinarith only [(hb G.2.2 h₂).2,mul_nonneg hD (sq_nonneg (t:ℝ))]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
