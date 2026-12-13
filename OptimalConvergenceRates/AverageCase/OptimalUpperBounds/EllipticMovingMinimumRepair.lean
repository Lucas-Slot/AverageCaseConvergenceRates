import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredRepairRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentLocalizedRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares

/-! Localized certificates at a moving real minimum, returned to the original
complex bidisk. All coefficient hypotheses are measured at the original center. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1300000 in
theorem elliptic_moving_minimum_repair {c D A : ℝ} (hc : 0 < c) (hD : 1 ≤ D) (hA : 0 ≤ A) :
    ∃ L G H ε V : ℝ, 1 ≤ L ∧ 0 < G ∧ 0 < H ∧ 0 < ε ∧ 0 < V ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {S τ U : ℝ}, 0 < S → S/(P.L : ℝ) ≤ 1/32 →
      0 < τ → 0 < U → U ≤ 1 → τ ≤ U → τ ≤ ε → (A+1)*U ≤ 1 → A*U ≤ 1/4 → L*U ≤ 1 →
      (P.f 0).re ≤ D*S^4 →
      (∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
        |directionalCoeff p (realSlice v) j| ≤ D*(S*U)^(4-j)) →
      (∀ v : Fin 2 → ℝ, c*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4) →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S) →
      P.K*(S/(P.L : ℝ))^2 ≤ D*τ →
      let f := fun x ↦ (P.f (realSlice (S • x))).re
      ∀ z, ‖z‖ ≤ A*U → f z ≤ (P.f 0).re → (∀ x, ellipticRadius x ≤ L*U → f z ≤ f (z+x)) →
        (∃ m ≤ 37, LocalSquareFactors P.f (S/4) (S^4*(H*τ*U^5)) (S^4*V) m) ∧
        ((∀ x, ellipticRadius x ≤ L*U → S^4*(G*τ*U^3*ellipticRadius x^2) ≤ f (z+x)-f z) →
          ∃ m ≤ 37, LocalSquareFactors P.f (S/4) 0 (S^4*V) m) := by
  let B := ellipticCenteredRepairBound D A
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hDB : D ≤ B := by
    dsimp [B,ellipticCenteredRepairBound]
    nlinarith only [mul_nonneg hD₀.le (pow_nonneg (by linarith only [hA] : 0 ≤ A+1) 4),hD₀]
  obtain ⟨L,G,H,ε,V,hL,hG,hH,hε,hV,repair⟩ :=
    elliptic_parent_localized_repair (by positivity : 0 < c/2) (hD.trans hDB)
  refine ⟨L,G,H,min ε (c/(46720*D)),V,hL,hG,hH,lt_min hε (by positivity),hV,?_⟩
  intro P p hp S τ U hS hSL hτ hU hU₁ hτU hτε hAU hquarter hLU h₀ hrows hpos h₅ h₆ f z hz hval hmin
  let y := S • z
  have hy : ‖y‖ ≤ A*(S*U) := by
    change ‖S • z‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hS.le]
    exact (mul_le_mul_of_nonneg_left hz hS.le).trans_eq (by ring)
  have hyS : ‖y‖ ≤ S/4 := hy.trans (by
    calc A*(S*U) = S*(A*U) := by ring
         _ ≤ S*(1/4) := mul_le_mul_of_nonneg_left hquarter hS.le
         _ = _ := by ring)
  have hsm := (le_div_iff₀ (show 0 < 46720*D by positivity)).mp (hτε.trans (min_le_right ..))
  obtain ⟨P',q,hP',hq,hr,hK,h₂,h₃,h₄,hfloor,hfifth⟩ :=
    elliptic_recentered_repair_rows P hp hD hA hS hSL hτ.le (hτU.trans hU₁) hU hU₁ hAU
      (by linarith only [hsm]) y hy (hyS.trans (by linarith only [hS])) hrows hpos h₅ h₆
  have hzero : (P'.f 0).re = f z := by rw [hP']; simp only [add_zero]; rfl
  have he (x : Fin 2 → ℝ) : (P'.f (realSlice (S • x))).re = f (z+x) := by
    rw [hP']
    change (P.f (realSlice y+realSlice (S • x))).re = (P.f (realSlice (S • (z+x)))).re
    congr 2
    ext1 i
    simp [realSlice,y,smul_add,mul_add]
  have hval' : (P'.f 0).re ≤ B*S^4 := hzero.le.trans (hval.trans (h₀.trans
    (mul_le_mul_of_nonneg_right hDB (pow_nonneg hS.le _))))
  have hmin' (x : Fin 2 → ℝ) (hx : ellipticRadius x ≤ L*U) : (P'.f 0).re ≤ (P'.f (realSlice (S • x))).re := by
    rw [hzero,he]
    exact hmin x hx
  obtain ⟨hshift,hexact⟩ := repair P' hq hS hr hτ hU hU₁ hτU (hτε.trans (min_le_left ..)) hLU hval'
    h₂ h₃ h₄ hfloor hfifth hK hmin'
  have pull {b : ℝ} {m : ℕ} (h : LocalSquareFactors P'.f (S/2) b (S^4*V) m) :
      LocalSquareFactors P.f (S/4) b (S^4*V) m := by
    apply h.pullback (fun v ↦ v-realSlice y) (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
    · intro v hv
      apply (norm_sub_le ..).trans
      rw [norm_realSlice_eq]
      linarith only [hv,hyS]
    · intro x _
      have hxy : realSlice x-realSlice y = realSlice (x-y) := by ext1 i; simp [realSlice]
      refine ⟨x-y,hxy,?_⟩
      rw [hP',←hxy]
      exact congrArg P.f (add_sub_cancel (realSlice y) (realSlice x)).symm
  constructor
  · obtain ⟨m,hm,hs⟩ := hshift
    exact ⟨m,hm,pull hs⟩
  · intro hg
    obtain ⟨m,hm,hs⟩ := hexact (fun x hx ↦ by rw [he,hzero]; exact hg x hx)
    exact ⟨m,hm,pull hs⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
