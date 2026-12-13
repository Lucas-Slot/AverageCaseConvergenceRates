import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexContactBudget
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexLongitudinalJets

/-! The contact and six-point estimates on the actual unsheared weak line.
All constants are explicit polynomials in the cutoff once the first
rectangle and the original jet bounds have been fixed. -/

noncomputable section

open Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem VertexTestFrame.constant_nonnegative {P : TaylorParent 2} (v : VertexTestFrame P) :
    0 ≤ v.coeff 0 0 := by
  have H := (Complex.nonneg_iff.mp (P.family.nonnegative 0 (by simp))).1
  have h₀ : directionalCoeff v.p (realSlice ![0,1]) 0 = (P.f 0).re := congrArg Complex.re (v.analytic.coeff_zero _)
  change 0 ≤ vertexJetCoeff v.p 0 0
  rw [← vertex_axis_coeff, h₀]
  have hz : (fun i : Fin 2 ↦ (((0 : Fin 2 → ℝ) i : ℝ) : ℂ)) = 0 := by ext i; simp
  rwa [hz] at H

theorem vertex_parent_longitudinal :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (P : TaylorParent 2) (v : VertexTestFrame P) (N : ℕ) {r t τ M : ℝ},
      v.covers r (1/128) → |v.γ*v.neck| ≤ c → ‖v.quartic‖ ≤ c →
      |v.coeff 0 4| ≤ t → 2*P.K/(P.L : ℝ)^2 ≤ t → τ^2 ≤ t →
      |v.coeff 1 2| ≤ τ → |v.coeff 1 3| ≤ τ → (∀ i < 5, |v.coeff (i+1) (4-i)| ≤ τ) →
      vertexWeakMass v.coeff t ≤ M →
      let A := v.contactConstant
      let J := A*(1+2*A*(M+1))
      let K₀ := 1+K*J*((v.γ^2)⁻¹+v.unscale)*(N+2 : ℝ)^4
      let D := 8*K₀*(1+4608*(4096*K₀)^5)
      let B := max |v.coeff 0 2| t
      let S := |v.coeff 0 1|+|v.coeff 0 3|+|v.coeff 0 5|
      chartCertificate P.f r (v.unscale*(3/4)^(N+3)) (v.unscale*384) 4 ∨
        (v.neck^2+v.coeff 0 0 ≤ K₀*(S+B) ∧ (4096*K₀ ≤ (P.L : ℝ)/2 →
          v.neck^2+v.coeff 0 0+S ≤ D*B ∧ ∀ s : ℝ, 1 ≤ s → s ≤ (P.L : ℝ)/2 →
            |v.coeff 0 3|+|v.coeff 0 5| ≤ 1024*(D+1)*B/s+2048*t*s^3)) := by
  obtain ⟨c,K,hc,hK,H⟩ := vertex_parent_contact
  refine ⟨c,K,hc,hK,?_⟩
  intro P v N r t τ M hr hb hR h₄ h₆ hτ h₂ h₃ h₅ hM A J K₀ D B S
  rcases H P v N hr hb hR with h|⟨hneck,hheight⟩
  · exact Or.inl h
  right
  let m := S+B
  have hm : 0 ≤ m := by dsimp [m,S,B]; positivity
  have hM' : 0 ≤ M := hm.trans hM
  have hg := v.scale_pos
  have ha := v.amplitude_pos
  have hT := v.radius_le
  have hA : 0 ≤ A := by dsimp [A,VertexTestFrame.contactConstant]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hu := v.unscale_pos
  have hK₀ : 1 ≤ K₀ := by dsimp only [K₀]; exact le_add_of_nonneg_right (by positivity)
  have he : ‖wienerVertical v.contact‖+‖v.contact‖^2 ≤ J*m :=
    vertex_contact_budget v h₄ h₆ hτ h₂ h₃ h₅ hM
  have h₁ : v.neck^2 ≤ (v.γ^2)⁻¹*(K*J*m) := by
    apply le_of_mul_le_mul_left (a := v.γ^2) _ (pow_pos hg _)
    calc _ = (v.γ*v.neck)^2 := (mul_pow ..).symm
         _ ≤ K*(J*m) := hneck.trans (mul_le_mul_of_nonneg_left he hK.le)
         _ = _ := by field_simp [hg.ne']
  have h₂' : v.coeff 0 0 ≤ v.unscale*(K*J*m*(N+2 : ℝ)^4) := by
    apply le_of_mul_le_mul_left (a := v.γ^2*v.a) _ (by positivity)
    apply (hheight.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq
    change _ = _*((v.γ^2*v.a)⁻¹*_)
    field_simp [hg.ne',ha.ne'] <;> ring
  have hn : 1 ≤ (N+2 : ℝ)^4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have h₃' := le_mul_of_one_le_right (show 0 ≤ (v.γ^2)⁻¹*(K*J*m) by positivity) hn
  have Hc : v.neck^2+v.coeff 0 0 ≤ K₀*m := by
    dsimp only [K₀]
    linarith only [h₁.trans h₃',h₂',hm]
  refine ⟨Hc,?_⟩
  intro hL
  have hdir : ‖(![0,1] : Fin 2 → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i; fin_cases i <;> norm_num
  have hs := vertex_longitudinal_control P v.analytic ![0,1] hdir (a := v.neck) (t := t) hK₀ hL
  simp only [vertex_axis_coeff,abs_of_nonneg v.constant_nonnegative] at hs
  exact hs h₄ h₆ Hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
