import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalComplexFactorBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedDiskDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! A logarithmic change of restart length gives factors on the full standard
bidisk with a polynomial norm bound. The shift in the outer objective is preserved. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem LocalSquareFactors.change_restart_length {F : (Fin 2 → ℂ) → ℂ} (x : Fin 2 → ℝ)
    {ℓ a R v B : ℝ} {k : ℕ} (hℓ : 0 < ℓ) (ha : 0 < a)
    (H : LocalSquareFactors (complexMicroProfile F x ℓ) (R/a) v B k) :
    LocalSquareFactors (complexMicroProfile F x (ℓ/a)) R (a^4*v) (a^4*B) k := by
  have hh := LocalSquareFactors.rescale_amplitude (f := complexMicroProfile F x (ℓ/a))
    ha (pow_nonneg ha.le 4) H (by
      intro y _
      have hpoint : ((ℓ/a : ℝ) : ℂ) • realSlice (a • y) = (ℓ : ℂ) • realSlice y := by
        ext1 i
        simp only [realSlice,Pi.smul_apply,Complex.ofReal_div,smul_eq_mul,Complex.ofReal_mul]
        field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
      simp only [complexMicroProfile,normalizedResidual,hpoint]
      simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hℓ.ne',Complex.ofReal_ne_zero.mpr ha.ne'])
  rwa [show a*(R/a)=R by field_simp] at hh

/-- Bounded fine jets control the real disk. A fixed bound on the logarithm
of the factor amplitude can therefore be chosen before the local factors. -/
theorem horizontal_restart_log_factors {D : ℝ} (hD : 1 ≤ D) :
    ∃ A ε : ℝ, 1 ≤ A ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) (x : Fin 2 → ℝ) {ℓ τ : ℝ}, 0 < ℓ → 0 < τ → ℓ*τ ≤ ε →
      ‖x‖ ≤ (P.L : ℝ)/2 → 1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue P.f) x ℓ
      (∀ j ≤ 4, ‖iteratedFDeriv ℝ j f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*(ℓ*τ) →
      ∀ {v B M : ℝ} {k : ℕ}, v ≤ 1 → 0 ≤ M → B ≤ Real.exp (2*M) →
      LocalSquareFactors (complexMicroProfile P.f x ℓ) 8 v B k →
      let a := 4*(1+M)
      LocalSquareFactors (complexMicroProfile P.f x (ℓ/a)) 8 (a^4*v) (a^4*(A*Real.exp 2)^2) k := by
  obtain ⟨_,_,_,_,H⟩ := horizontal_restart_disk_parent hD
  obtain ⟨E,_,ε,hE,_,hε,Hdisk⟩ := H (by norm_num : (0 : ℝ) ≤ 8)
  let A := E+2
  have hA : 1 ≤ A := by dsimp only [A]; linarith
  refine ⟨A,ε,hA,hε,?_⟩
  intro P x ℓ τ hℓ hτ hε₁ hx hrad htail f hj h₅ v B M k hv hM hB hs a
  obtain ⟨_,_,_,_,_,_,hjets,_⟩ := Hdisk P x hℓ hτ hε₁ hx hrad htail hj h₅
  apply LocalSquareFactors.change_restart_length x hℓ (show 0 < a by dsimp only [a]; positivity)
  have he : B ≤ (A*Real.exp M)^2 := by
    rw [two_mul,Real.exp_add,← sq] at hB
    exact hB.trans (pow_le_pow_left₀ (Real.exp_pos _).le (le_mul_of_one_le_left (Real.exp_pos _).le hA) 2)
  apply hs.log_radius (by norm_num) (zero_le_one.trans hA) hM he
  intro y hy
  have hval := hjets 0 (by decide) y (mem_closedBall_zero_iff.mpr hy)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hval
  have hid := congrFun (realChartValue_complexMicroProfile P.f x ℓ) y
  change (complexMicroProfile P.f x ℓ (realSlice y)).re = f y at hid
  rw [hid]
  have hfy : f y ≤ E := (le_abs_self _).trans hval
  dsimp only [A]; nlinarith only [hE,hfy,hv,sq_nonneg E]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
