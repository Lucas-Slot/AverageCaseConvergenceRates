import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellDrift
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMidpoint

/-! # The angular certificate at a trace-free center with a moving fourth jet -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem perturbed_midpoint_parent {P₀ D : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) :
    ∃ η R L ε : ℝ, 0 < η ∧ P₀ ≤ R ∧ 0 < L ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      (∀ k, ‖(realBinaryRow p 5).coeff k‖ ≤ D*τ) →
      (∀ k ≤ 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ D) →
      (∃ u v, realBinaryRow p 3 = circleHarmonic 3 u v) →
      ∀ α β : ℝ, |α|+|β| ≤ η →
      let Q := midpointQuarticRow α β
      (∀ i : Fin 5, |(realBinaryRow p 4).coeff i-Q.coeff i| ≤ D*τ) →
      let s (i : Fin 4) := ‖circleEval (ellipticReferenceRows p Q i)‖
      (∀ i, s i ≤ L*τ) ∨ ∃ m ≤ 6,
        LocalSquareFactors P.f (P₀/4) 0 (R^4*(1296*(P.K+1))) m := by
  obtain ⟨B,hB,hcomp⟩ := harmonic_angular_comparable
  let B₁ := max B 8
  let C₀ := 6*(1+2*B₁)
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (hB.trans (le_max_left ..))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let η := min (1/80) ((1/32)/(80*C₀))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let E := D + 20*‖ellipticRotation‖*D
  have hED : D ≤ E := le_add_of_nonneg_right (by positivity)
  have hE := hD.trans hED
  obtain ⟨R,L,ε₁,hR,hL,hε₁,Hel⟩ := physical_elliptic_shell_perturbed hP hB₁ hE
    (by positivity : 0 ≤ 3240*D) hD₀.le (by norm_num : (0 : ℝ) < 1/8) (by norm_num)
  refine ⟨η,R,L,min ε₁ (η/D),hη,hR,hL,lt_min hε₁ (div_pos hη hD₀),?_⟩
  intro P p hp τ hτ hε hr ht h₅ hjets hcubic α β hgap Q hdrift s
  by_cases hh : ∀ i, s i ≤ L*τ
  · exact Or.inl hh
  right
  push Not at hh
  have hτD := (le_div_iff₀ hD₀).mp (hε.trans (min_le_right ..))
  have hgap₁ : |α|+|β| ≤ 1 := hgap.trans ((min_le_left ..).trans (by norm_num))
  have hctrl := midpoint_quartic_control hgap₁
  have hqdeg := midpointQuarticRow_degree α β
  have hmid (i : ℕ) : ‖(realBinaryRow p 4 - roundQuarticRow).coeff i‖ ≤ 2*η := by
    by_cases hi : i<5
    · have h₀ := hdrift ⟨i,hi⟩
      have h₁ := hctrl.1 i
      change |(realBinaryRow p 4).coeff i-Q.coeff i| ≤ _ at h₀
      change ‖(Q-roundQuarticRow).coeff i‖ ≤ |α|+|β| at h₁
      simp only [coeff_sub, Real.norm_eq_abs] at h₁ ⊢
      have htri := norm_sub_le_norm_sub_add_norm_sub ((realBinaryRow p 4).coeff i) (Q.coeff i) (roundQuarticRow.coeff i)
      simp only [Real.norm_eq_abs] at htri
      linarith only [htri,h₀,h₁,hgap,hτD]
    · have hz : (realBinaryRow p 4).coeff i = 0 := coeff_eq_zero_of_natDegree_lt ((binaryRow_degree _).trans_lt (by omega))
      have hQz : Q.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hqdeg.trans_lt (by omega))
      have h₁ := hctrl.1 i
      change ‖(Q-roundQuarticRow).coeff i‖ ≤ |α|+|β| at h₁
      rw [coeff_sub,hz,←hQz,←coeff_sub]
      exact h₁.trans (hgap.trans (by linarith only [hη]))
  have hfloor := round_taylor_fourth (mul_nonneg (by norm_num) hη.le) (by linarith only [min_le_left (1/80 : ℝ) ((1/32)/(80*C₀))] : 2*η ≤ 1/40) hmid
  have hclose : 40*(2*η)*C₀ ≤ 1/32 := by
    have H₀ := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<80) hC₀)).mp (min_le_right (1/80 : ℝ) ((1/32)/(80*C₀)))
    dsimp only [η]
    linarith only [H₀]
  refine Hel P hp hτ (hε.trans (min_le_left ..))
    (hr.trans (mul_le_mul_of_nonneg_right hED (sq_nonneg _)))
    (ht.trans (mul_le_mul_of_nonneg_right hED (sq_nonneg _)))
    (fun k ↦ (h₅ k).trans (mul_le_mul_of_nonneg_right hED hτ.le))
    (fun i v hv ↦ (hjets i (by omega) v hv).trans (le_self_pow₀ hD (by omega)))
    (fun v ↦ by linarith only [(hfloor.1 v).1])
    ((mul_le_mul_of_nonneg_right hfloor.2 hC₀.le).trans hclose)
    (ellipticReferenceRows p Q) (ellipticReferenceRows_degree p hqdeg) ?_ s ?_ (fun _ ↦ le_rfl) ?_ hh
  · intro T hT
    apply (elliptic_reference_error p hqdeg (mul_nonneg hD₀.le hτ.le) hdrift (zero_lt_one.trans_le hT)).trans
    have H₁ : 20*‖ellipticRotation‖*D ≤ E := le_add_of_nonneg_left hD₀.le
    have H₂ := le_mul_of_one_le_right (zero_le_one.trans hE) hT
    nlinarith only [mul_le_mul_of_nonneg_right (H₁.trans H₂) hτ.le]
  · intro i
    refine ⟨norm_nonneg _,?_⟩
    by_cases hi : i=3
    · subst i
      change ‖circleEval (ellipticAngularDerivative 4 Q)‖ ≤ _
      exact (midpoint_angular_ceiling hgap₁).trans (by linarith only [hD])
    · simp only [s,ellipticReferenceRows,if_neg hi,ellipticTaylorRows]
      exact angular_jet_ceiling hD₀.le i (hjets (i.val+1) (by omega))
  · intro i k
    have HH (l : Fin 4) (hlt : l ≠ 3) (he : ∃ a b, ellipticTaylorRows p l =
        ellipticAngularDerivative (l.val+1) (circleHarmonic (l.val+1) a b)) :
        |(ellipticReferenceRows p Q l).coeff k| ≤ B₁ * s l := by
      obtain ⟨a,b,he⟩ := he
      simp only [s,ellipticReferenceRows,if_neg hlt,he]
      exact (hcomp l a b k).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    fin_cases i
    · exact HH 0 (by decide) (low_angular_harmonic 0 (realBinaryRow p 1) (binaryRow_degree _))
    · exact HH 1 (by decide) (low_angular_harmonic 1 (realBinaryRow p 2) (binaryRow_degree _))
    · obtain ⟨u,v,h⟩ := hcubic
      exact HH 2 (by decide) ⟨u,v,congrArg (ellipticAngularDerivative 3) h⟩
    · change |(ellipticAngularDerivative 4 Q).coeff k| ≤ B₁ * ‖circleEval (ellipticAngularDerivative 4 Q)‖
      exact (hctrl.2 k).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
