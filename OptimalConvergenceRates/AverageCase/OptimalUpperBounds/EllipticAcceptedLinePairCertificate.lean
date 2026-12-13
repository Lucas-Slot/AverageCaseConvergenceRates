import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairAngularRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairTaylorBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairUniformParent

/-! A successful two-line subtraction gives an exact certificate on the prescribed
physical target. All angular thresholds are fixed before the subtraction weight. -/

noncomputable section

open Set Metric Complex Polynomial Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_accepted_linepair_certificate {P₀ D : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) :
    ∃ b L ε K : ℝ, 1 ≤ b ∧ 1 ≤ L ∧ 0 < ε ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 3| ≤ D*τ) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      (∀ j, |(realBinaryRow p 4).coeff j-roundQuarticRow.coeff j| ≤ D*τ) →
      ∀ n m v : ℂ, ‖n‖=1 → ‖m‖=1 → L*‖v‖ ≤ 1 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ b →
        let z := (x 0:ℂ)+(x 1:ℂ)*I
        (L*τ)*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤
          (P.f (realSlice x)).re-ellipticParentValue P v) →
      ∃ s ≤ 7, LocalSquareFactors P.f (P₀/4) 0 K s := by
  obtain ⟨b,ε₀,E,hb,hε₀,hE,parent⟩ := elliptic_linepair_uniform_parent hD
  let A := E+(D+96)+27*(D+64)+243*D
  have hD₀ := zero_lt_one.trans_le hD
  have hE₀ := zero_lt_one.trans_le hE
  have hAE : E ≤ A := by dsimp only [A]; linarith
  have hAl : D+96 ≤ A := by dsimp only [A]; linarith
  have hA₃ : 27*(D+64) ≤ A := by dsimp only [A]; linarith
  have hA₅ : 243*D ≤ A := by dsimp only [A]; linarith
  obtain ⟨L,ε₁,R,hL,hε₁,hR,repair⟩ := elliptic_linepair_angular_repair hP (hE.trans hAE)
  let ε := min ε₀ (min ε₁ (min ((1/4096)/L) ((1/40)/D)))
  let K := max (R^4*(1296*(E+1))) (16*(P₀/4+1)^4)
  have hL₀ := zero_lt_one.trans_le hL
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ (lt_min (by positivity) (by positivity)))
  refine ⟨b,L,ε,K,hb,hL,hε,le_max_of_le_right (by positivity),?_⟩
  intro P p hp τ hτ hτε hrad htail hlow h₃ h₅ h₄ n m v hn hm hv hpair
  have hsmall := hτε.trans ((min_le_right ..).trans (min_le_right ..))
  let t := L*τ
  have ht := mul_nonneg hL₀.le hτ.le
  have ht₁ : t ≤ 1/4096 := by
    have H := (le_div_iff₀ hL₀).mp (hsmall.trans (min_le_left ..))
    simpa only [t,mul_comm L] using H
  have hv₁ := (le_mul_of_one_le_left (norm_nonneg v) hL).trans hv
  have htv : t*‖v‖ ≤ τ := by nlinarith only [mul_le_mul_of_nonneg_right hv hτ.le]
  have hshift := (le_div_iff₀ hD₀).mp (hsmall.trans (min_le_right ..))
  have hfloor := round_taylor_fourth (mul_nonneg hD₀.le hτ.le)
    (by linarith only [hshift] : D*τ ≤ 1/40) (fun j ↦ by simpa only [coeff_sub,Real.norm_eq_abs] using h₄ j)
  obtain ⟨T,hf,hK,hr,htail'⟩ := parent P hp hτ (hτε.trans (min_le_left ..)) ht ht₁ hrad htail hlow h₅
    (fun x ↦ by linarith only [(hfloor.1 x).1]) n m v hn hm hv₁ hpair
  obtain ⟨q,hq⟩ := T.family.analytic 0 (mem_closedBall_self T.L.coe_nonneg)
  have hq' := hq
  rw [hf] at hq'
  obtain ⟨hl,hh₃,hh₅,href⟩ := elliptic_linepair_subtracted_bounds hn hm hv₁ ht (ht₁.trans (by norm_num)) htv hτ.le hD₀.le
    hp hq' hlow h₃ h₅ (fun j ↦ h₄ j)
  obtain ⟨s,hs,H⟩ := repair T hq hτ (hτε.trans ((min_le_right ..).trans (min_le_left ..)))
    (hr.trans (mul_le_mul_of_nonneg_right hAE (sq_nonneg _)))
    (htail'.trans (mul_le_mul_of_nonneg_right hAE (sq_nonneg _)))
    (fun j ↦ (hh₅ j).trans (mul_le_mul_of_nonneg_right hA₅ hτ.le))
    (fun i x hx ↦ (hl i x hx).trans hAl) (fun j ↦ (hh₃ j).trans (mul_le_mul_of_nonneg_right hA₃ hτ.le))
    n m hn hm (fun j ↦ (href j).trans (mul_le_mul_of_nonneg_right (by linarith only [hAl] : D ≤ A) hτ.le))
  rw [hf] at H
  have hr₀ : 0 ≤ P₀/4 := by linarith
  have H' := elliptic_restore_linepair hn hm hr₀ ht H
  refine ⟨s+1,by omega,H'.mono le_rfl (max_le ?_ ?_)⟩
  · have Hk := mul_le_mul_of_nonneg_left (add_le_add hK (le_rfl : (1:ℝ) ≤ 1)) (by norm_num : (0:ℝ) ≤ 1296)
    exact (mul_le_mul_of_nonneg_left Hk (pow_nonneg (by linarith only [hR,hP] : 0 ≤ R) 4)).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    have hpow := pow_le_pow_left₀ (add_nonneg hr₀ (norm_nonneg _)) (add_le_add le_rfl hv₁) 4
    nlinarith only [mul_le_mul (by linarith only [ht₁] : 16*t ≤ 16) hpow (pow_nonneg (add_nonneg hr₀ (norm_nonneg _)) 4) (by norm_num)]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
