import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexDenominatorTail

/-! The units multiplying the actual pure Taylor slots are uniformly
close to one on the protected complex disk in the sampled coordinates. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem inverse_power_unit_bound (j : ℕ) {u v : ℂ} (hu : ‖u-1‖ ≤ 1/2) :
    ‖v/u^j-1‖ ≤ (2 : ℝ)^j * (‖v-1‖ + 2*‖u-1‖) := by
  have hn := norm_sub_norm_le (1 : ℂ) u
  rw [norm_one,norm_sub_rev] at hn
  have hpos : 0 < ‖u‖ := by linarith
  have hne := norm_pos_iff.mp hpos
  have hrec : ‖u⁻¹‖ ≤ 2 := by
    rw [norm_inv,←one_div,div_le_iff₀ hpos]
    linarith
  have herr : ‖u⁻¹-1‖ ≤ 2*‖u-1‖ := by
    rw [show u⁻¹-1 = u⁻¹*(1-u) by field_simp, norm_mul,norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hrec (norm_nonneg _)
  have H (k : ℕ) : ‖(u⁻¹)^k-1‖ ≤ ((2 : ℝ)^k-1)*‖u⁻¹-1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (u⁻¹)^(k+1)-1=u⁻¹*((u⁻¹)^k-1)+(u⁻¹-1) by ring]
      apply (norm_add_le ..).trans
      rw [norm_mul,pow_succ]
      nlinarith only [mul_le_mul hrec ih (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have he : v/u^j-1 = (v-1)*(u⁻¹)^j + ((u⁻¹)^j-1) := by rw [div_eq_mul_inv,←inv_pow]; ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrec j) (norm_nonneg (v-1))
  have h₂ := (H j).trans (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ)^j-1 ≤ 2^j) (norm_nonneg _))
  nlinarith only [h₁,h₂.trans (mul_le_mul_of_nonneg_left herr (by positivity))]

def complexTiltMultiplier {n : ℕ} (d : ℕ) (p : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  1 - ((∑ i, (z i)^2) / chartDenominator (realSlice p + z))^d

theorem complex_multiplier_bounds (n d j : ℕ) (hd : 1 ≤ d) (hj : j ≤ 2*d) (B : ℝ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (p : Fin n → ℝ) (U : ChartFrame n), ‖frameParameters p U‖ ≤ B →
      ∀ w : Fin n → ℂ, ‖w‖ ≤ r →
      let D := rationalDenominator d p U
      let z := complexFrame U w
      let κ := complexTiltMultiplier d p z
      let T := MvPowerSeries.truncTotal (2*d-j+1) (D : MvPowerSeries (Fin n) ℝ)
      κ ≠ 0 ∧ evalComplex w D ≠ 0 ∧
        ‖(evalComplex w T / evalComplex w D)/κ^j-1‖ ≤ C*‖w‖ := by
  obtain ⟨A,hA,hpol⟩ := uniform_denominator_tail n d B
  let L := (n : ℝ)*max 1 B
  let H := 1+(n : ℝ)*L^2
  let r := 1/(8*H)
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left ..))
  have hH : 1 ≤ H := by dsimp [H]; exact le_add_of_nonneg_right (by positivity)
  have hH₀ := zero_lt_one.trans_le hH
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity : 0 < 8*H)).mpr (by linarith)
  refine ⟨r,(2 : ℝ)^j*(2^d*A+4*H),hr,by positivity,?_⟩
  intro p U hp w hw D z κ T
  have hw₁ := hw.trans hr₁
  have hnorm : ‖z‖ ≤ L*‖w‖ := by
    apply complexFrame_bound _ _ (zero_le_one.trans (le_max_left ..))
    intro i k
    exact (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ i).trans
      (((le_max_right ..).trans (le_max_left ..) : ‖fun i j ↦ U (Pi.single j 1) i‖ ≤ ‖frameParameters p U‖).trans
        (hp.trans (le_max_right ..))))
  have hsum : ∑ i, ‖z i‖^2 ≤ H*‖w‖ := by
    calc _ ≤ ∑ _i : Fin n, (L*‖w‖)^2 := sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans hnorm) 2
         _ ≤ H*‖w‖ := by
           simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
           dsimp only [H]
           nlinarith only [mul_le_mul_of_nonneg_left (sq_le (norm_nonneg _) hw₁) (show 0 ≤ (n:ℝ)*L^2 by positivity),norm_nonneg w]
  have hsmall : H*‖w‖ ≤ 1/8 := (mul_le_mul_of_nonneg_left hw hH₀.le).trans_eq (by dsimp [r]; field_simp)
  let Y := chartDenominator (realSlice p+z)
  have hY : 1/2 ≤ ‖Y‖ := by
    apply chartDenominator_norm_lower
    simp only [Pi.add_apply,Complex.add_im,realSlice,ofReal_im,zero_add]
    apply (sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      (sq_abs (z i).im) ▸ pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)).trans
    linarith only [hsum,hsmall]
  have hY₀ : 0 < ‖Y‖ := by linarith
  have hD : evalComplex w D = Y^d := evalComplex_rationalDenominator d p U w
  have hratio : ‖(∑ i, (z i)^2)/Y‖ ≤ 2*H*‖w‖ := by
    rw [norm_div,div_le_iff₀ hY₀]
    apply (norm_sum_le ..).trans
    simp only [norm_pow]
    nlinarith only [hsum,mul_le_mul_of_nonneg_left hY (show 0 ≤ 2*H*‖w‖ by positivity)]
  have hκ : ‖κ-1‖ ≤ 2*H*‖w‖ := by
    change ‖1-((∑ i, (z i)^2)/Y)^d-1‖ ≤ _
    rw [show 1-((∑ i, (z i)^2)/Y)^d-1 = -((∑ i, (z i)^2)/Y)^d by ring,norm_neg,norm_pow]
    apply le_trans _ hratio
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg _) (by linarith only [hratio,hsmall]) hd
  have hκ' : ‖κ-1‖ ≤ 1/2 := by linarith only [hκ,hsmall]
  have hD₀ : evalComplex w D ≠ 0 := hD ▸ pow_ne_zero _ (norm_pos_iff.mp hY₀)
  refine ⟨fun h ↦ by rw [h,zero_sub,norm_neg,norm_one] at hκ'; linarith,hD₀,?_⟩
  have hnear : ‖evalComplex w T/evalComplex w D-1‖ ≤ 2^d*A*‖w‖ := by
    rw [div_sub_one hD₀,norm_div,div_le_iff₀ (norm_pos_iff.mpr hD₀),norm_sub_rev]
    apply (hpol p U hp (2*d-j+1) w hw₁).trans
    have H₁ : ‖w‖^(2*d-j+1) ≤ ‖w‖ := by
      simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg w) hw₁ (by omega : 1 ≤ 2*d-j+1)
    have H₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hY d
    have H₃ : (1:ℝ) ≤ 2^d*‖evalComplex w D‖ := by
      rw [hD,norm_pow]
      calc _ = (2:ℝ)^d*(1/2)^d := by rw [←mul_pow]; norm_num
           _ ≤ _ := mul_le_mul_of_nonneg_left H₂ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left H₁ hA.le,mul_le_mul_of_nonneg_left H₃ (show 0 ≤ A*‖w‖ by positivity)]
  apply (inverse_power_unit_bound j hκ').trans
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hnear (mul_le_mul_of_nonneg_left hκ (by norm_num : (0:ℝ) ≤ 2)))
    (show (0:ℝ) ≤ 2^j by positivity)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
