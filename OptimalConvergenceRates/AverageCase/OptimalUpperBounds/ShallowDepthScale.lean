import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalShallowWells
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowDirectionalWeights

/-! The depth-dependent physical radius for shallow quartics. A fifth-order
coefficient along a distinguished axis only costs the square root of the
depth. Degrees six and above are controlled by the outer analytic bound. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shallow_depth_scale_of_radius {L K : ℝ} (hL : 0 < L) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {h c A b : ℝ} (hh : 0 < h) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (r t : DiskCompression) (hr : 0 < (r : ℝ)) (ht : 0 < (t : ℝ)) :
    let T := c*min (r : ℝ) (t : ℝ)*L
    let τ := h/L
    let F (k i : ℕ) := h^k/h^4*(realBinaryRow p k).coeff i
    h ≤ T → 3*A*(h/T) ≤ b → 3*(A*c) ≤ b → 8192*K*c^2 ≤ b →
    (∀ k ≤ 3, ∀ i ≤ k, |F k i| ≤ A ∧ |F k i| ≤ A*(r : ℝ)^(2-(k-i)) ∧ |F k i| ≤ A*(t : ℝ)^(2-i)) →
    (∀ i ≤ 5, |F 5 i| ≤ A*τ) → |F 5 5| ≤ A*τ*(r : ℝ) → |F 5 0| ≤ A*τ*(t : ℝ) →
    shallowCoefficientTest p T r t b ∧ 8192*K*(T/L)^2 ≤ b*min ((r : ℝ)^2) ((t : ℝ)^2) := by
  intro T τ F hhT hbudget hfifth htail hlo hhi hx hy
  have hm : 0 < min (r : ℝ) (t : ℝ) := lt_min hr ht
  have hT : 0 < T := mul_pos (mul_pos hc hm) hL
  have hτ : 0 ≤ τ := div_nonneg hh.le hL.le
  have hrat := (div_le_one hT).mpr hhT
  have he : T / h * τ = c*min (r : ℝ) (t : ℝ) := by dsimp only [T,τ]; field_simp
  constructor
  · intro k hk i hi
    rcases hk with hk|rfl
    · obtain ⟨hb₀,hb₁,hb₂⟩ := hlo k hk i hi
      have hw := thinWeight_le_of_directional hr ht (i,k-i) hA hb₀ hb₁ hb₂
      have hres : T^k/T^4*(realBinaryRow p k).coeff i=(h/T)^(4-k)*F k i := by
        have hTp : T^4=T^k*T^(4-k) := by rw [← pow_add]; congr 1; omega
        have hhp : h^4=h^k*h^(4-k) := by rw [← pow_add]; congr 1; omega
        dsimp only [F]; rw [hTp,hhp,div_pow]; field_simp
      rw [hres,abs_mul,abs_of_nonneg (pow_nonneg (div_nonneg hh.le hT.le) _),
        mul_left_comm]
      have hp : (h/T)^(4-k) ≤ h/T := by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hh.le hT.le) hrat (by omega : 1 ≤ 4-k)
      exact (mul_le_mul hp hw (mul_nonneg (zero_le_one.trans (thinWeight_bounds ..).1) (abs_nonneg _))
        (div_nonneg hh.le hT.le)).trans ((mul_comm ..).le.trans hbudget)
    · have hres : T^5/T^4*(realBinaryRow p 5).coeff i=(T/h)*F 5 i := by dsimp [F]; field_simp
      rw [hres]
      apply (fifth_weight_from_axes hr ht (i,5-i) hA hτ (div_nonneg hT.le hh.le) hc.le he.le (hhi i hi) _ _).trans hfifth
      · intro h
        have : i=5 := by change 5-i=0 at h; omega
        simpa [this] using hx
      · intro h
        change i=0 at h
        simpa [h] using hy
  · have hsq : (min (r : ℝ) (t : ℝ))^2 = min ((r : ℝ)^2) ((t : ℝ)^2) := by
      rcases le_total (r : ℝ) (t : ℝ) with H|H
      · rw [min_eq_left H,min_eq_left (pow_le_pow_left₀ hr.le H _)]
      · rw [min_eq_right H,min_eq_right (pow_le_pow_left₀ ht.le H _)]
    rw [show T/L=c*min (r : ℝ) (t : ℝ) by dsimp [T]; field_simp,mul_pow,← mul_assoc,hsq]
    exact mul_le_mul_of_nonneg_right htail (le_min (sq_nonneg _) (sq_nonneg _))

theorem shallow_depth_scale (P : StoppingInput 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {h c A b : ℝ} (hh : 0 < h) (hc : 0 < c) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (r t : DiskCompression) (hr : 0 < (r : ℝ)) (ht : 0 < (t : ℝ)) :
    let T := c*min (r : ℝ) (t : ℝ)*(P.L : ℝ)
    let τ := h/(P.L : ℝ)
    let F (k i : ℕ) := h^k/h^4*(realBinaryRow p k).coeff i
    h ≤ T → 3*A*(h/T) ≤ b → 3*(A*c) ≤ b → 8192*P.K*c^2 ≤ b →
    (∀ k ≤ 3, ∀ i ≤ k, |F k i| ≤ A ∧ |F k i| ≤ A*(r : ℝ)^(2-(k-i)) ∧ |F k i| ≤ A*(t : ℝ)^(2-i)) →
    (∀ i ≤ 5, |F 5 i| ≤ A*τ) → |F 5 5| ≤ A*τ*(r : ℝ) → |F 5 0| ≤ A*τ*(t : ℝ) →
    shallowCoefficientTest p T r t b ∧ 8192*P.K*(T/P.L)^2 ≤ b*min ((r : ℝ)^2) ((t : ℝ)^2) :=
  shallow_depth_scale_of_radius P.radius_pos p hh hc hA hb r t hr ht

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
