import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFirstRectangle
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexUniformLineEstimate

/-! The weak-line estimate from the ordinary Taylor coefficients of an analytic
parent. All rectangle choices are internal, with a fixed physical disk and
a uniform polynomial in the cutoff degree. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexPhysicalJetSize (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (a : ℝ) :=
  let c := vertexJetCoeff p
  (vertexNeck a c)^2+(c 1 0)^2+c 0 0+(|c 0 1|+|c 0 3|+|c 0 5|)+|c 0 2|

theorem vertex_raw_line_estimate {M : ℝ} (hM : 1 ≤ M) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
      HasFPowerSeriesAt P.f p 0 → ∀ {a t τ : ℝ}, 0 < a → a ≤ M → a⁻¹ ≤ M →
      let j := vertexJetCoeff p
      a*j 2 2=1 → a*j 0 2 ≤ 1/2 → (∀ i k, i+k ≤ 5 → |j i k| ≤ M) →
      |j 0 4| ≤ t → 2*P.K/(P.L : ℝ)^2 ≤ t → τ^2 ≤ t →
      |j 1 2| ≤ τ → |j 1 3| ≤ τ → (∀ i < 5, |j (i+1) (4-i)| ≤ τ) →
      ∀ N : ℕ, let B := C*(N+2 : ℝ)^d
        chartCertificate P.f (1/256) (B*(3/4)^(N+3)) (B*(384*9^(N+4))) (8*(N+5)+1) ∨
          vertexPhysicalJetSize p a ≤ B*(t+1/(P.L : ℝ)^2) := by
  obtain ⟨c,hc,H⟩ := vertex_uniform_line_estimate
  let I := vertexFirstInverse M c
  let W := vertexFirstWidth M
  let T := W*I
  let J := vertexHorizontalBound M
  let A := 5000*(1+M)*T^6
  let D := 1+M+I+W+J+A+I^2*M
  have hm := zero_le_one.trans hM
  have hJ : 0 ≤ J := by dsimp [J,vertexHorizontalBound]; positivity
  have hI : 1 ≤ I := by
    change 1 ≤ 1+256*(1+5*M^2)+(J+M^2)/c
    linarith only [sq_nonneg M,div_nonneg (add_nonneg hJ (sq_nonneg M)) hc.le]
  have hi := zero_lt_one.trans_le hI
  have hW : 0 ≤ W := by dsimp [W,vertexFirstWidth]; positivity
  have hT : 0 ≤ T := mul_nonneg hW hi.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hi₂ : 0 ≤ I^2*M := by positivity
  have hDD : 1 ≤ D ∧ M ≤ D ∧ I ≤ D ∧ W ≤ D ∧ J ≤ D ∧ A ≤ D ∧ I^2*M ≤ D := by
    dsimp only [D]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hm,hi.le,hW,hJ,hA,hi₂]
  obtain ⟨hd,hMD,hID,hWD,hJD,hAD,hinvD⟩ := hDD
  obtain ⟨C,d,hC,hh⟩ := H hd
  let V := M^4+M^2+5*M
  let F := C+V+64*V*T^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have htail : 0 ≤ 64*V*T^2 := by positivity
  have hF : 0 < F := by dsimp only [F]; linarith only [hC,hV,htail]
  refine ⟨F,d,hF,?_⟩
  intro P p hp a t τ ha haM ha' j hnorm hδ hcoeff h₄ h₆ hτ h₂ h₃ h₅ N B
  have hR : 0 < (P.L : ℝ) := P.radius_pos
  have ht := (sq_nonneg _).trans hτ
  have hn : 1 ≤ (N+2 : ℝ)^d := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hFB : F ≤ B := le_mul_of_one_le_right hF.le hn
  have hcB : C*(N+2 : ℝ)^d ≤ B := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [F]; linarith only [hV,htail]
  have hVB : V ≤ B := (by dsimp only [F]; linarith only [hC,htail] : V ≤ F).trans hFB
  have hTB : 64*V*T^2 ≤ B := (by dsimp only [F]; linarith only [hC,hV] : 64*V*T^2 ≤ F).trans hFB
  have raw : vertexPhysicalJetSize p a ≤ V := by
    have hu := (vertex_shear_uniform hM ha haM j hcoeff).1
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h₁' := pow_le_pow_left₀ (abs_nonneg _) (hcoeff 1 0 (by decide)) 2
    rw [sq_abs] at h₁ h₁'
    change (vertexNeck a j)^2+(j 1 0)^2+j 0 0+(|j 0 1|+|j 0 3|+|j 0 5|)+|j 0 2| ≤ M^4+M^2+5*M
    nlinarith only [h₁,h₁',(le_abs_self _).trans (hcoeff 0 0 (by decide)),
      hcoeff 0 1 (by decide),hcoeff 0 2 (by decide),hcoeff 0 3 (by decide),hcoeff 0 5 (by decide)]
  by_cases htM : t ≤ M
  case neg =>
    right
    have ht₁ := hM.trans (le_of_not_ge htM)
    exact raw.trans (hVB.trans (le_mul_of_one_le_right (hF.le.trans hFB)
      (ht₁.trans (le_add_of_nonneg_right (by positivity)))))
  by_cases hL : T/(P.L : ℝ) ≤ 1/8
  case neg =>
    right
    have hspan : (P.L : ℝ) ≤ 8*T := by
      have hh := (lt_div_iff₀ hR).mp (lt_of_not_ge hL)
      linarith only [hh]
    have hpow := pow_le_pow_left₀ hR.le hspan 2
    have hs : V ≤ B/(P.L : ℝ)^2 := by
      rw [le_div_iff₀ (pow_pos hR _)]
      exact (mul_le_mul_of_nonneg_left hpow hV).trans ((by ring : V*(8*T)^2=64*V*T^2).le.trans hTB)
    apply raw.trans (hs.trans _)
    calc B/(P.L : ℝ)^2 = B*(1/(P.L : ℝ)^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (hF.le.trans hFB)
  obtain ⟨v,hp',ha₀,hγ,hTv,hcov,hb,hq,hJ',hW'⟩ := vertex_first_rectangle P hp hM ha haM hc hnorm hcoeff hL
  have hj : v.coeff = j := congrArg vertexJetCoeff hp'
  have hg : v.γ^2 ≤ 1 := pow_le_one₀ v.scale_pos.le (hγ ▸ (inv_le_one₀ hi).mpr hI)
  have Hv : VertexCostBounds v D := by
    refine ⟨?_,?_,?_,ha₀ ▸ ha'.trans hMD,hW'.trans hWD,hJ'.trans hJD⟩
    · apply le_trans _ hAD
      change 5000*(1+v.γ^2*v.a)*v.T^6 ≤ 5000*(1+M)*T^6
      rw [hTv,ha₀]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ((mul_le_of_le_one_left ha.le hg).trans haM)) (by norm_num)) (by positivity)
    · change (v.γ^2*v.a)⁻¹ ≤ _
      rw [hγ,ha₀,mul_inv_rev,← inv_pow,inv_inv,mul_comm]
      exact (mul_le_mul_of_nonneg_left ha' (sq_nonneg _)).trans hinvD
    · rw [hγ,inv_inv]; exact hID
  have Hf : VertexFrameBounds v t τ D := by
    refine ⟨hd,ha₀ ▸ haM.trans hMD,hW'.trans hWD,?_,htM.trans hMD,?_,h₆,hτ,?_,?_,?_⟩ <;> rw [hj]
    · exact fun i k hik ↦ (hcoeff i k hik).trans hMD
    · exact h₄
    · exact h₂
    · exact h₃
    · exact h₅
  rcases hh P v N Hv Hf (by norm_num) hcov hb hq (by simpa only [ha₀,hj] using hδ) with Hs|Hj
  · exact Or.inl (Hs.weaken_bounds (mul_le_mul_of_nonneg_right hcB (by positivity))
      (mul_le_mul_of_nonneg_right hcB (by positivity)) le_rfl)
  · right
    change vertexPhysicalJetSize v.p v.a ≤ _ at Hj
    rw [hp',ha₀] at Hj
    exact Hj.trans (mul_le_mul_of_nonneg_right hcB (by positivity))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
