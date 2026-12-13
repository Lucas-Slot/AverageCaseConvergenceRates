import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCoarseRadialCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRescaling

/-! A fixed dilation removes the unit upper bound on the positive conic radius
while restoring the prescribed target and the amplitude in physical coordinates. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_bounded_radial_certificate {b D T : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) (hT : 1 ≤ T) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ {R τ d : ℝ}, 0 < R → R ≤ T → 0 < τ → τ ≤ κ*R^5 →
      ∀ {P : ℂ × ℂ → ℂ}, AnalyticOnNhd ℂ P (ball 0 (T*(8*b))) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (T*(8*b)), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (T*(8*b)), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) d P w) →
      LocalSquareFactors (ellipticPhysicalProfile (R^2) d P ∘ ellipticNullCoordinates) (b/64) 0 (K+max 0 d) 4 := by
  obtain ⟨κ,K,hκ,hK,H⟩ := elliptic_coarse_radial_certificate hb hD
  have hT₀ := zero_lt_one.trans_le hT
  have hT₄ := pow_pos hT₀ 4
  have hTc := Complex.ofReal_ne_zero.mpr hT₀.ne'
  refine ⟨κ/T^5,T^4*K,by positivity,mul_nonneg hT₄.le hK,?_⟩
  intro R τ d hR hRT hτ ht P hP hbP hpos
  let Y (w : ℂ × ℂ) := P ((T:ℂ) • w)/(T:ℂ)^4
  have mem (w : ℂ × ℂ) (hw : w ∈ ball 0 (8*b)) : (T:ℂ) • w ∈ ball 0 (T*(8*b)) := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hT₀.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hT₀
  have he (w : ℂ × ℂ) : (T:ℂ)^4 * ellipticPhysicalProfile ((R/T)^2) (d/T^4) Y w =
      ellipticPhysicalProfile (R^2) d P ((T:ℂ) • w) := by
    simp only [ellipticPhysicalProfile,Y,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Complex.ofReal_pow,Complex.ofReal_div]
    field_simp [hTc] <;> ring
  have hs := H (div_pos hR hT₀) ((div_le_one hT₀).mpr hRT) hτ (ht.trans_eq (by rw [div_pow]; ring))
    (c₀:=d/T^4) (P:=Y) (fun w hw ↦ ((hP _ (mem w hw)).comp
      (f:=fun v : ℂ × ℂ ↦ (T:ℂ) • v) (((T:ℂ) • ContinuousLinearMap.id ℂ (ℂ × ℂ)).analyticAt w)).div_const) (fun w hw ↦ by
      change ‖P ((T:ℂ) • w)/(T:ℂ)^4‖ ≤ D*τ
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hT₀.le]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀ hT)).trans (hbP _ (mem w hw))) (fun w hw hwr ↦ by
        have hwr' : ((T:ℂ) • w).2 = conj ((T:ℂ) • w).1 := by simp [hwr]
        have hn := hpos _ (mem w hw) hwr'
        have hh : ellipticPhysicalProfile ((R/T)^2) (d/T^4) Y w =
            ellipticPhysicalProfile (R^2) d P ((T:ℂ) • w)/(T:ℂ)^4 :=
          (eq_div_iff (pow_ne_zero 4 hTc)).mpr ((mul_comm ..).trans (he w))
        rw [hh]
        exact div_nonneg hn (by exact_mod_cast hT₄.le))
  have hback (z : Fin 2 → ℂ) : ellipticNullCoordinates ((T:ℂ) • z) = (T:ℂ) • ellipticNullCoordinates z := by
    apply Prod.ext <;> simp [ellipticNullCoordinates] <;> ring
  have full := LocalSquareFactors.rescale_quartic hT₀ hs
    (f:=ellipticPhysicalProfile (R^2) d P ∘ ellipticNullCoordinates) (fun x _ ↦ by
      simp only [Function.comp_apply,hback]
      exact he _)
  have hc : T^4*(max 0 (d/T^4))=max 0 d := by
    rw [mul_max_of_nonneg _ _ hT₄.le,mul_zero,mul_div_cancel₀ _ hT₄.ne']
  apply full.mono (le_mul_of_one_le_left (by linarith only [hb] : 0 ≤ b/64) hT)
  rw [mul_add,hc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
