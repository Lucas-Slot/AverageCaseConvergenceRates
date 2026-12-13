import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellPreShear

noncomputable section
open Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- The angular test only sees a quadratic-size cubic trace after a
linear-size shear of a linear-size harmonic cubic. -/
theorem elliptic_harmonic_cubic_trace_bound {d s A B t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hd : |d-1| ≤ t) (hs : |s| ≤ t) (ha : |A| ≤ t) (hb : |B| ≤ t) :
    let r := (ellipticCubicShear d s 1 * ellipticCubicBasis).mulVec ![A,B,0,0]
    |(3*r 0+r 2)/4|+|(r 1+3*r 3)/4| ≤ 20*t^2 := by
  intro r
  have hd₂ : |d| ≤ 2 := by rw [abs_le] at hd ⊢; constructor <;> linarith
  have Hd : |d^2-1| ≤ 3*t := by
    rw [show d^2-1 = (d-1)*(d+1) by ring,abs_mul]
    have Hp : |d+1| ≤ 3 := (abs_add_le ..).trans (by norm_num; linarith)
    exact (mul_le_mul hd Hp (abs_nonneg _) ht).trans_eq (mul_comm _ _)
  have Hs : |s^2| ≤ t := by
    rw [abs_pow,pow_two]
    exact (mul_le_mul hs (hs.trans ht₁) (abs_nonneg _) ht).trans_eq (mul_one _)
  have Hs₁ := Hs.trans ht₁
  have Hd₁ : |d^2| ≤ 4 := by
    rw [abs_pow]
    calc |d|^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hd₂ 2
         _ = 4 := by norm_num
  have Hx : |d^2-1+s^2| ≤ 4*t := (abs_add_le ..).trans (by linarith only [Hd,Hs])
  have Hy : |d^2+s^2-3| ≤ 8 := (abs_sub _ _).trans (by
    norm_num
    linarith only [abs_add_le (d^2) (s^2),Hd₁,Hs₁])
  have Hz : |d^2-1+3*s^2| ≤ 6*t := (abs_add_le ..).trans (by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [Hd,Hs])
  have H₁ : |A*(d^2-1+s^2)+2*B*s| ≤ t*(4*t)+2*t*t := (abs_add_le ..).trans (by
    simp only [abs_mul]; norm_num; gcongr)
  have H₂ : |A*s*(d^2+s^2-3)+B*(d^2-1+3*s^2)| ≤ t*t*8+t*(6*t) := (abs_add_le ..).trans (by
    simp only [abs_mul]; gcongr)
  obtain ⟨Tx,Ty⟩ := elliptic_harmonic_cubic_trace_identity d s A B
  change |(3*r 0+r 2)/4|+|(r 1+3*r 3)/4| ≤ _
  rw [Tx,Ty]
  simp only [abs_div,abs_mul]
  norm_num
  calc _ ≤ 3*2*(t*(4*t)+2*t*t)/4+3*(t*t*8+t*(6*t))/4 := by gcongr
       _ ≤ _ := by nlinarith only [sq_nonneg t]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
