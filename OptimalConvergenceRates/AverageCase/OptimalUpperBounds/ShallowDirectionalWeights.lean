import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinCoordinates

/-! Conversion from pure and mixed longitudinal coefficient bounds to the
joint norm on two shallow directions. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thinWeight_le_of_directional {r t : DiskCompression} (hr : 0 < (r : ℝ)) (ht : 0 < (t : ℝ))
    (i : ℕ × ℕ) {b v : ℝ} (hb : 0 ≤ b) (h : |v| ≤ b)
    (hx : |v| ≤ b*(r : ℝ)^(2-i.2)) (hy : |v| ≤ b*(t : ℝ)^(2-i.1)) :
    thinWeight r t i * |v| ≤ 3*b := by
  have H (p : DiskCompression) (hp : 0 < (p : ℝ)) (j : ℕ) (hv : |v| ≤ b*(p : ℝ)^(2-j)) :
      ((p : ℝ)^2)⁻¹*(p : ℝ)^j*|v| ≤ b := by
    have hh := mul_le_mul_of_nonneg_left hv (pow_nonneg hp.le j)
    have hpow : (p : ℝ)^(j+(2-j)) ≤ (p : ℝ)^2 :=
      pow_le_pow_of_le_one hp.le p.property.2 (by omega)
    rw [mul_assoc,← div_eq_inv_mul,div_le_iff₀ (pow_pos hp _)]
    calc _ ≤ (p : ℝ)^j*(b*(p : ℝ)^(2-j)) := hh
         _ = b*(p : ℝ)^(j+(2-j)) := by rw [pow_add]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow hb
  have h₁ := H r hr i.2 hx
  have h₂ := H t ht i.1 hy
  simp only [thinWeight,normalDegree,ite_true,Bool.false_eq_true,ite_false,add_mul,one_mul]
  linarith only [h,h₁,h₂]

theorem fifth_weight_from_axes {r t : DiskCompression} (hr : 0 < (r : ℝ)) (ht : 0 < (t : ℝ))
    (i : ℕ × ℕ) {F A τ T : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {c : ℝ} (hc : 0 ≤ c) (hscale : T*τ ≤ c*min (r : ℝ) (t : ℝ))
    (hbulk : |F| ≤ A*τ) (h₁ : i.2 = 0 → |F| ≤ A*τ*(r : ℝ))
    (h₂ : i.1 = 0 → |F| ≤ A*τ*(t : ℝ)) :
    thinWeight r t i * |T*F| ≤ 3*(A*c) := by
  have hscale' (p : DiskCompression) (hmin : min (r : ℝ) (t : ℝ) ≤ p) :
      T*τ ≤ c*(p : ℝ) := hscale.trans (mul_le_mul_of_nonneg_left hmin hc)
  have he : |T*F| = T*|F| := by rw [abs_mul,abs_of_nonneg hT]
  have H (p : DiskCompression) (hp : 0 < (p : ℝ)) (hmin : min (r : ℝ) (t : ℝ) ≤ p) :
      |T*F| ≤ A*c*(p : ℝ) := by
    rw [he]
    calc _ ≤ T*(A*τ) := mul_le_mul_of_nonneg_left hbulk hT
         _ = A*(T*τ) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (hscale' p hmin) hA).trans_eq (by ring)
  have hb : |T*F| ≤ A*c := (H r hr (min_le_left ..)).trans (mul_le_of_le_one_right (mul_nonneg hA hc) r.property.2)
  have H' (p : DiskCompression) (hp : 0 < (p : ℝ)) (hmin : min (r : ℝ) (t : ℝ) ≤ p)
      (j : ℕ) (hax : j=0 → |F| ≤ A*τ*(p : ℝ)) : |T*F| ≤ A*c*(p : ℝ)^(2-j) := by
    match j with
    | 0 =>
      rw [he]
      norm_num only [Nat.sub_zero]
      calc _ ≤ T*(A*τ*(p : ℝ)) := mul_le_mul_of_nonneg_left (hax rfl) hT
           _ = (A*(p : ℝ))*(T*τ) := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left (hscale' p hmin) (mul_nonneg hA hp.le)).trans_eq (by ring)
    | 1 => simpa using H p hp hmin
    | j+2 => simpa using hb
  exact thinWeight_le_of_directional hr ht i (mul_nonneg hA hc) hb
    (H' r hr (min_le_left ..) i.2 h₁) (H' t ht (min_le_right ..) i.1 h₂)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
