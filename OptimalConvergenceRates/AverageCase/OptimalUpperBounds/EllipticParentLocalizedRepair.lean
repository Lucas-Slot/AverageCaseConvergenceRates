import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentTaylorRepair

/-! Localized repair in the coordinates and at the amplitude of an actual analytic
Taylor parent. Both heights use the same physical disk and factor bound. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- An interior minimum on the real comparison disk kills every directional
linear coefficient of the true Taylor series. -/
theorem TaylorParent.elliptic_stationary_of_min (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {S R : ℝ}
    (hS : 0 < S) (hR : 0 < R)
    (hmin : ∀ x, ellipticRadius x ≤ R → (P.f 0).re ≤ (P.f (realSlice (S • x))).re)
    (x : Fin 2 → ℝ) : directionalCoeff p (realSlice x) 1 = 0 := by
  have hc : Continuous fun t : ℝ ↦ ellipticRadius ((t/S) • x) := by
    unfold ellipticRadius squaredDistance
    fun_prop
  have h₀ : ellipticRadius (((0 : ℝ)/S) • x) < R := by simpa [ellipticRadius,squaredDistance] using hR
  have hm : IsLocalMin (fun t : ℝ ↦ (P.f ((t : ℂ) • realSlice x)).re) 0 := by
    filter_upwards [hc.continuousAt.eventually_lt_const h₀] with t ht
    have H := hmin ((t/S) • x) ht.le
    have he : realSlice (S • ((t/S) • x)) = (t : ℂ) • realSlice x := by
      rw [smul_smul,show S*(t/S)=t by field_simp]
      ext1 i
      simp [realSlice]
    simpa only [he,Complex.ofReal_zero,zero_smul] using H
  have hv : HasDerivAt (fun z : ℂ ↦ z • realSlice x) (realSlice x) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const (realSlice x)
  have hP : HasFDerivAt P.f (continuousMultilinearCurryFin1 ℂ (Fin 2 → ℂ) ℂ (p 1)) ((0 : ℂ) • realSlice x) := by
    simpa only [zero_smul] using hp.hasFDerivAt
  have hh := (hP.comp_hasDerivAt 0 hv).real_of_complex
  have hvec : Fin.snoc (0 : Fin 0 → (Fin 2 → ℂ)) (realSlice x) = fun _ ↦ realSlice x := by ext1 i; fin_cases i; rfl
  exact hm.hasDerivAt_eq_zero (by simpa only [directionalCoeff,Function.comp_def,continuousMultilinearCurryFin1_apply,hvec] using hh)

set_option maxHeartbeats 1300000 in
theorem elliptic_parent_localized_repair {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ L G H ε V : ℝ, 1 ≤ L ∧ 0 < G ∧ 0 < H ∧ 0 < ε ∧ 0 < V ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {S τ U : ℝ}, 0 < S → S/(P.L : ℝ) ≤ 1/8 →
      0 < τ → 0 < U → U ≤ 1 → τ ≤ U → τ ≤ ε → L*U ≤ 1 →
      (P.f 0).re ≤ D*S^4 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 2| ≤ D*S^2) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 3| ≤ D*S*U) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 4| ≤ D) →
      (∀ x : Fin 2 → ℝ, c*ellipticRadius x^4 ≤ directionalCoeff p (realSlice x) 4) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ/S) →
      P.K*(S/(P.L : ℝ))^2 ≤ D*τ →
      (∀ x, ellipticRadius x ≤ L*U → (P.f 0).re ≤ (P.f (realSlice (S • x))).re) →
      (∃ m ≤ 37, LocalSquareFactors P.f (S/2) (S^4*(H*τ*U^5)) (S^4*V) m) ∧
      ((∀ x, ellipticRadius x ≤ L*U →
        S^4*(G*τ*U^3*ellipticRadius x^2) ≤ (P.f (realSlice (S • x))).re - (P.f 0).re) →
        ∃ m ≤ 37, LocalSquareFactors P.f (S/2) 0 (S^4*V) m) := by
  let B := 17000*D
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨L,G,H,ε,V,hL,hG,hH,hε,hV,repair⟩ := elliptic_localized_repair hc hB
  refine ⟨L,G,H,ε,V,hL,hG,hH,hε,hV,?_⟩
  intro P p hp S τ U hS hSL hτ hU hU₁ hτU hτε hLU h₀ h₂ h₃ h₄ hel h₅ h₆ hmin
  have h₁ := P.elliptic_stationary_of_min hp hS (mul_pos (zero_lt_one.trans_le hL) hU) hmin
  let F (z : Fin 2 → ℂ) := ((S^4)⁻¹ : ℂ)*P.f ((S : ℂ) • z)
  let c₀ := (P.f 0).re/S^4
  let q := ellipticScaledRow p S
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hS₄ : 0 < S^4 := pow_pos hS _
  have hzero := (Complex.nonneg_iff.mp (P.family.nonnegative 0 (by simp))).1
  have hz : (fun i : Fin 2 ↦ (((0 : Fin 2 → ℝ) i : ℝ) : ℂ)) = 0 := by ext; simp
  rw [hz] at hzero
  have hc₀ : 0 ≤ c₀ := div_nonneg hzero hS₄.le
  have hc₁ : c₀ ≤ B := ((div_le_iff₀ hS₄).mpr h₀).trans (by dsimp [B]; linarith)
  have hcId : S^4*c₀ = (P.f 0).re := by dsimp [c₀]; field_simp
  have hq₂ : ‖homogeneousWiener 2 (q 2)‖ ≤ B := by
    refine (ellipticScaledRow_bound p hS (show 0 ≤ D*S^2 by positivity) 2 h₂).trans ?_
    calc _ = 81*D := by norm_num; field_simp <;> ring
         _ ≤ B := by dsimp [B]; linarith
  have hq₃ : ‖homogeneousWiener 3 (q 3)‖ ≤ B*U := by
    refine (ellipticScaledRow_bound p hS (show 0 ≤ D*S*U by positivity) 3 h₃).trans ?_
    calc _ = 432*D*U := by norm_num; field_simp <;> ring
         _ ≤ B*U := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hU.le
  have hq₄ : ‖homogeneousWiener 4 (q 4)‖ ≤ B := by
    refine (ellipticScaledRow_bound p hS hD₀ 4 h₄).trans ?_
    calc _ = 2025*D := by norm_num; field_simp <;> ring
         _ ≤ B := by dsimp [B]; linarith
  have hqpos (x : Fin 2 → ℝ) : c*ellipticRadius x^4 ≤ MvPolynomial.eval x (ellipticRow 4 (q 4)) := by
    simpa only [q,ellipticScaledRow_direction p S (by decide : 4 ≤ 4),div_self hS₄.ne',one_mul] using hel x
  have hrestore (x : Fin 2 → ℝ) : ((S^4 : ℝ) : ℂ)*F (realSlice x) = P.f (realSlice (S • x)) := by
    dsimp only [F]
    rw [Complex.ofReal_pow,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hS₄.ne'),one_mul]
    congr 1
    ext1 i
    simp [realSlice]
  have hreal (x : Fin 2 → ℝ) : S^4*(F (realSlice x)).re = (P.f (realSlice (S • x))).re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      congrArg Complex.re (hrestore x)
  have hlocal (x : Fin 2 → ℝ) (hx : ellipticRadius x ≤ L*U) : c₀ ≤ (F (realSlice x)).re := by
    apply (div_le_iff₀ hS₄).mpr
    rw [mul_comm,hreal]
    exact hmin x hx
  obtain ⟨shifted,exactOfGrowth⟩ := repair hτ hU hU₁ hτU hτε hLU hc₀ hc₁
    (q 2) (q 3) (q 4) (tailTaylorPart p S).1 (ellipticScaledRow_degree ..)
    (ellipticScaledRow_degree ..) (ellipticScaledRow_degree ..) hq₂ hq₃ hq₄ hqpos
    (P.elliptic_tail_low hp hS hSL) (P.elliptic_tail_bound hp hS hSL hD₀ hτ.le h₆ h₅)
    F (P.elliptic_stationary_expansion hp hS hSL h₁) hlocal
  have transfer {m : ℕ} {a : ℝ} (ha : LocalSquareFactors F (1/2) a V m) :
      LocalSquareFactors P.f (S/2) (S^4*a) (S^4*V) m := by
    simpa only [mul_one_div] using ha.rescale_amplitude hS hS₄.le (fun x _ ↦ hrestore x)
  constructor
  · obtain ⟨m,hm,ha⟩ := shifted
    exact ⟨m,hm,transfer ha⟩
  · intro hgrowth
    obtain ⟨m,hm,ha⟩ := exactOfGrowth (fun x hx ↦ by
      apply le_of_mul_le_mul_left (a := S^4) _ hS₄
      rw [mul_sub,hreal,hcId]
      exact hgrowth x hx)
    exact ⟨m,hm,by simpa only [mul_zero] using transfer ha⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
