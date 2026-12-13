import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseGramLift

/-! Analyticity and uniform amplitudes of the lifted Gram rows and their
mixed correction. The width of the weak column gives a factor of the
analytic ratio in the correction. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {c : ℕ → ℕ → ℝ} {ρ margin α β R M : ℝ} {g : TransverseLineGram c ρ margin}
  (a : TransverseAffineColumn g (-β))
  (p : TransverseAlignedFactors (transverseGraphPolynomial c α β margin) R a.base M)

theorem transverse_padded_weak_bound {D τ r : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hρ : ρ ≤ τ^2)
    (hC : ∀ y, |transverseAxisSix c y| ≤ D*τ^2*(1+|y|)^6) (i : Fin (g.rows+1))
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
    AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ transversePaddedRow g.weak i (u 1)) z ∧
      ‖transversePaddedRow g.weak i (z 1)‖ ≤ transverseWeakAmplitude D r*τ := by
  have hr := (norm_nonneg _).trans hz
  have hL : 0 ≤ transverseWeakAmplitude D r := by unfold transverseWeakAmplitude; positivity
  refine Fin.cases ⟨analyticAt_const,by simpa only [transversePaddedRow,Fin.cases_zero,norm_zero] using mul_nonneg hL hτ⟩
    (fun j ↦ ?_) i
  have hproj := (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  exact ⟨(AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) ((g.weak j).map ofRealHom) (z 1) (mem_univ _)).comp
    (f := fun z : Fin 2 → ℂ ↦ z 1) hproj,g.weak_bound hD hτ hρ hC j ((norm_le_pi_norm z 1).trans hz)⟩

theorem transverse_gram_lift_bounds {D W r A τ : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hrR : r < R) (hα : |α| ≤ W) (hβ : |β| ≤ W) (hc : c 2 2 ≤ D)
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hρ : ρ ≤ τ^2) (hC : ∀ y, |transverseAxisSix c y| ≤ A*τ^2*(1+|y|)^6)
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
    let L := transverseWeakAmplitude A r
    let U := (D+1)*(r+W*r+W)+M
    let V := (D+1)*W+2*M
    (∀ i, AnalyticAt ℂ (transverseLiftRow a p i) z ∧ ‖transverseLiftRow a p i z‖^2 ≤ (L*τ+U*r)^2) ∧
    (AnalyticAt ℂ (transverseGramChange a p) z ∧ ‖transverseGramChange a p z‖ ≤ 24*L*V*τ) := by
  intro L U V
  have hr := (norm_nonneg _).trans hz
  have hL : 0 ≤ L := by dsimp only [L,transverseWeakAmplitude]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have H (i) := transverse_extension_bounds a p hD hW hM hR hrR hα hβ hc i z hz
  have H' (i) := transverse_padded_weak_bound (g := g) hA hτ hρ hC i z hz
  have hx := (norm_le_pi_norm z 0).trans hz
  have hproj := (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  constructor
  · intro i
    refine ⟨(H' i).1.add ((H i).1.1.mul hproj),pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    apply (norm_add_le ..).trans
    rw [norm_mul]
    exact add_le_add (H' i).2 (mul_le_mul (H i).1.2 hx (norm_nonneg _) hU)
  · constructor
    · apply AnalyticAt.mul analyticAt_const
      apply Finset.analyticAt_fun_sum
      exact fun i _ ↦ (H' i).1.mul (H i).2.1
    · have hrow (i) : ‖transversePaddedRow g.weak i (z 1)*transverseColumnChange a p i z‖ ≤ (L*τ)*V := by
        rw [norm_mul]
        exact mul_le_mul (H' i).2 (H i).2.2 (norm_nonneg _) (mul_nonneg hL hτ)
      have hsum := (norm_sum_le ..).trans (sum_le_sum (s := univ) (fun i _ ↦ hrow i))
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
      have hcount : (g.rows : ℝ) ≤ 11 := by exact_mod_cast g.rows_le
      dsimp only [transverseGramChange]
      rw [norm_mul]
      norm_num only [Complex.norm_ofNat]
      nlinarith only [hsum,mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ L*τ*V)]

theorem transverse_gram_lift_real (hR : 0 < R) (x : Fin 2 → ℝ) (hx : |x 0| < R) :
    (∀ i, (transverseLiftRow a p i (realSlice x)).im=0) ∧ (transverseGramChange a p (realSlice x)).im=0 := by
  have hpad (i : Fin (g.rows+1)) : (transversePaddedRow g.weak i (x 1)).im=0 := by
    refine Fin.cases rfl (fun j ↦ ?_) i
    simp [transversePaddedRow]
  have H (i) := transverse_extension_real a p hR i x hx
  constructor
  · intro i
    simp only [transverseLiftRow,realSlice,add_im,mul_im,hpad,(H i).1,ofReal_im,zero_mul,mul_zero,add_zero]
  · have hh (i : Fin (g.rows+1)) :
        (transversePaddedRow g.weak i (x 1)*transverseColumnChange a p i (realSlice x)).im=0 := by
      simp only [mul_im,hpad,(H i).2,zero_mul,mul_zero,add_zero]
    simp only [transverseGramChange,realSlice,mul_im,im_sum,hh,sum_const_zero,mul_zero,zero_mul,add_zero]
    norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
