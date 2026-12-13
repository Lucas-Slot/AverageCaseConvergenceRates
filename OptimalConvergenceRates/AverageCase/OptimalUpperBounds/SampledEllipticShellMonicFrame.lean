import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMonicShear

/-! # The conformal normal frame of a perturbed monic quartic -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem elliptic_abs_sub_one {x : ℝ} (hx : 0 ≤ x) : |x-1| ≤ |x^2-1| := by
  calc _ ≤ |x-1| * (x+1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
       _ = |x^2-1| := by rw [← abs_of_nonneg (show 0 ≤ x+1 by positivity),← abs_mul]; congr 1; ring

/-- An arbitrary true monic quartic of small coefficient error admits a near-identity
positive shear and scale in which its only nonradial part is a fourth harmonic. -/
theorem elliptic_monic_normal_frame {ε b c l m : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/128)
    (hb : |b| ≤ ε) (hc : |c| ≤ ε) (hl : |l| ≤ ε) (hm : |m| ≤ ε) :
    ∃ s d γ u v : ℝ, |s| ≤ ε ∧ 1/2 ≤ d ∧ d ≤ 2 ∧ |d-1| ≤ 7*ε ∧
      |γ-1| ≤ 13*ε ∧ |u|+|v| ≤ 16*ε ∧ ∀ x : ℝ,
      ellipticMonicQuartic b c l m (d*x+s) =
        γ*(x^2+1)^2+u*(x^4-6*x^2+1)+v*(4*x^3-4*x) := by
  have he := hε₁.trans (by norm_num : (1:ℝ)/128 ≤ 1)
  obtain ⟨s,hs,hzero⟩ := elliptic_monic_shear_root (m:=m) hε he hb hc hl
  let Q := ellipticMonicQuartic b c l m s
  let R := Real.sqrt Q
  let d := Real.sqrt R
  let u := d^2*(2*(R-1)-6*s^2-3*b*s-c)/8
  let v := d^3*(4*s+b)/4
  let γ := d^4-u
  have hQ : |Q-1| ≤ 7*ε := elliptic_monic_shift_height hε he hb hc hl hm hs
  have hQp : 0 ≤ Q := by linarith only [(abs_le.mp hQ).1,hε₁]
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hRR : R^2 = Q := Real.sq_sqrt hQp
  have hdd : d^2 = R := Real.sq_sqrt hR
  have hRerr : |R-1| ≤ 7*ε := (elliptic_abs_sub_one hR).trans (by rw [hRR]; exact hQ)
  have hderr : |d-1| ≤ 7*ε := (elliptic_abs_sub_one hd).trans (by rw [hdd]; exact hRerr)
  have hdlo : 1/2 ≤ d := by linarith only [(abs_le.mp hderr).1,hε₁]
  have hdhi : d ≤ 2 := by linarith only [(abs_le.mp hderr).2,hε₁]
  have hRhi : R ≤ 2 := by linarith only [(abs_le.mp hRerr).2,hε₁]
  have hs₁ := hs.trans he
  have hs₂ : |s|^2 ≤ ε := by
    calc _ = |s| * |s| := by ring
         _ ≤ 1*ε := mul_le_mul hs₁ hs (abs_nonneg _) zero_le_one
         _ = _ := one_mul _
  have hu : |u| ≤ 6*ε := by
    have H : |2*(R-1)-6*s^2-3*b*s-c| ≤ 24*ε := by
      calc _ ≤ |2*(R-1)-6*s^2-3*b*s|+|c| := abs_sub _ _
           _ ≤ (|2*(R-1)-6*s^2|+|3*b*s|)+|c| := by gcongr; exact abs_sub _ _
           _ ≤ ((|2*(R-1)|+|6*s^2|)+|3*b*s|)+|c| := by gcongr; exact abs_sub _ _
           _ ≤ ((2*(7*ε)+6*ε)+3*ε*1)+ε := by
             simp only [abs_mul,abs_pow]; norm_num; gcongr <;> first | simpa only [sq_abs] using hs₂ | linarith only [hb,he]
           _ = _ := by ring
    dsimp only [u]
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),hdd]
    norm_num
    calc _ ≤ 2*(24*ε)/8 := by gcongr
         _ = _ := by ring
  have hv : |v| ≤ 10*ε := by
    have H : |4*s+b| ≤ 5*ε := (abs_add_le ..).trans (by rw [abs_mul]; norm_num; linarith only [hs,hb])
    dsimp only [v]
    rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg hd _)]
    norm_num
    calc _ ≤ (2:ℝ)^3*(5*ε)/4 := by gcongr
         _ = _ := by ring
  have hdQ : d^4 = Q := by rw [show d^4 = (d^2)^2 by ring,hdd,hRR]
  have hγ : |γ-1| ≤ 13*ε := by
    rw [show γ-1 = (Q-1)-u by dsimp only [γ]; rw [hdQ]; ring]
    exact (abs_sub _ _).trans (by linarith only [hQ,hu])
  refine ⟨s,d,γ,u,v,hs,hdlo,hdhi,hderr,hγ,by linarith only [hu,hv],?_⟩
  intro x
  change 4*s^3+3*b*s^2+2*(2+c)*s+l+(4*s+b)*R = 0 at hzero
  have hrw : ellipticMonicQuartic b c l m (d*x+s) =
      d^4*x^4+d^3*(4*s+b)*x^3+d^2*(6*s^2+3*b*s+2+c)*x^2+
      d*(4*s^3+3*b*s^2+2*(2+c)*s+l)*x+Q := by
    dsimp only [Q,ellipticMonicQuartic]; ring
  rw [hrw,←hdQ]
  dsimp only [γ,u,v]
  rw [←hdd] at hzero ⊢
  linear_combination d*x*hzero

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
