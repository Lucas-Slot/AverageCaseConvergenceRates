import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentConicProfile

/-! The global and central perturbation bounds for a sampled Taylor parent after
the two-line estimate, with the mixed cubic error of the sampled center. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_mixed_cubic_bound (T : ℂ) {w : ℂ × ℂ} {s : ℝ} (hw : ‖w‖ ≤ s) :
    ‖ellipticMixedCubic T w‖ ≤ ‖T‖*s^3 := by
  have hs := (norm_nonneg _).trans hw
  have hu := (le_max_left ‖w.1‖ ‖w.2‖).trans hw
  have hv := (le_max_right ‖w.1‖ ‖w.2‖).trans hw
  have hmid : ‖(T*w.1+conj T*w.2)/2‖ ≤ ‖T‖*s := by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_conj]
    linarith only [mul_le_mul_of_nonneg_left hu (norm_nonneg T),mul_le_mul_of_nonneg_left hv (norm_nonneg T)]
  dsimp only [ellipticMixedCubic]
  rw [norm_mul,norm_mul]
  exact (mul_le_mul hmid (mul_le_mul hu hv (norm_nonneg _) hs) (by positivity) (by positivity)).trans_eq (by ring)

theorem elliptic_parent_conic_error (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {D τ s : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hs : 0 < s) (hL : s ≤ (P.L:ℝ)/2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (h₆ : 2*P.K/(P.L:ℝ)^2 ≤ D*τ) (h : Fin 4 → ℂ) {T : ℂ} (hT : ‖T‖ ≤ D*τ^2)
    {w : ℂ × ℂ} (hw : ‖w‖ ≤ s) :
    AnalyticAt ℂ (ellipticParentPerturbation P p h T) w ∧
      ‖ellipticParentPerturbation P p h T w-ellipticConicModes h w‖ ≤
        D*τ^2*s^3+1458*(D*τ)*s^5+D*τ*s^6 := by
  obtain ⟨ha,hb⟩ := elliptic_parent_quartic_error P hp hs hL (mul_nonneg hD hτ) h₅
    ((ellipticCartesianCoordinates_norm w).trans hw)
  have hc : AnalyticAt ℂ (ellipticConicModes h) w := Finset.analyticAt_fun_sum _ fun j _ ↦
    (analyticAt_const.mul (analyticAt_fst.pow _)).add (analyticAt_const.mul (analyticAt_snd.pow _))
  have hm : AnalyticAt ℂ (ellipticMixedCubic T) w := (((analyticAt_const.mul analyticAt_fst).add
    (analyticAt_const.mul analyticAt_snd)).div_const).mul (analyticAt_fst.mul analyticAt_snd)
  refine ⟨(hc.add hm).add (ha.comp (ellipticCartesianCoordinates_analytic w)),?_⟩
  have H := (elliptic_mixed_cubic_bound T hw).trans (mul_le_mul_of_nonneg_right hT (pow_nonneg hs.le _))
  rw [show ellipticParentPerturbation P p h T w-ellipticConicModes h w =
    ellipticMixedCubic T w+ellipticQuarticRemainder P p (ellipticCartesianCoordinates w) by
      dsimp only [ellipticParentPerturbation]; abel]
  apply (norm_add_le ..).trans
  linarith only [H,hb,mul_le_mul_of_nonneg_right h₆ (pow_nonneg hs.le 6)]

theorem elliptic_parent_conic_bounds {b D E B : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) (hE : 0 ≤ E) (hB : 0 ≤ B) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 4*b ≤ (P.L:ℝ)/2 → ∀ {R τ β : ℝ}, 0 < R → R ≤ 1 →
      0 ≤ τ → τ ≤ 1 → τ ≤ E*R^2 → 0 ≤ β → β ≤ B →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ → ∀ (h : Fin 4 → ℂ) (T : ℂ), ‖T‖ ≤ D*τ^2 →
      ‖ellipticScaledModes R h‖ ≤ τ*R^4*β →
      let X := ellipticParentPerturbation P p h T
      AnalyticOnNhd ℂ X (ball 0 (4*b)) ∧ (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖X w‖ ≤ V*τ) ∧
        ∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖X w-ellipticConicModes h w‖ ≤ V*τ*R^5 := by
  let L := 4*b
  let V₁ := 8*L^4*B+D*L^3+1458*D*L^5+D*L^6
  let V₂ := 8^3*D*E+1458*D*8^5+D*8^6
  let V := 1+V₁+V₂
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hv₁ : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hv₂ : 0 ≤ V₂ := by dsimp [V₂]; positivity
  refine ⟨V,by dsimp only [V]; linarith,?_⟩
  intro P p hp hPL R τ β hR hR₁ hτ hτ₁ hτR hβ hβB h₅ h₆ h T hT hh X
  have err {s : ℝ} (hs : 0 < s) (hsL : s ≤ (P.L:ℝ)/2) {w : ℂ × ℂ} (hw : ‖w‖ ≤ s) :=
    elliptic_parent_conic_error P hp hD₀ hτ hs hsL h₅ h₆ h hT hw
  have hraw := (ellipticScaledModes_raw_bound hR hR₁ hτ hβ hh).trans (mul_le_mul_of_nonneg_left hβB hτ)
  refine ⟨fun w hw ↦ (err hL₀ hPL (mem_ball_zero_iff.mp hw).le).1,?_,?_⟩
  · intro w hw
    have hw' : ‖w‖ ≤ L := (mem_ball_zero_iff.mp hw).le
    have H := (ellipticConicModes_norm (h := h) hL hw').trans (mul_le_mul_of_nonneg_left hraw (by positivity))
    have ht := mul_le_of_le_one_right hτ hτ₁
    have he := (err hL₀ hPL hw').2
    have heq : X w = (X w-ellipticConicModes h w)+ellipticConicModes h w := (sub_add_cancel ..).symm
    rw [heq]
    apply (norm_add_le ..).trans
    apply le_trans (b := V₁*τ)
    · dsimp only [V₁,X] at *
      linarith only [H,he,mul_le_mul_of_nonneg_left ht (mul_nonneg hD₀ (pow_nonneg hL₀.le 3))]
    · exact mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) hτ
  · intro w hw
    have hsL : 8*R ≤ (P.L:ℝ)/2 := le_trans (by linarith only [hR₁,hb] : 8*R ≤ 4*b) hPL
    have he := (err (by positivity : 0 < 8*R) hsL hw).2
    have h₃ : τ^2*R^3 ≤ E*τ*R^5 := by
      nlinarith only [mul_le_mul_of_nonneg_left hτR (mul_nonneg hτ (pow_nonneg hR.le 3))]
    have h₆' : R^6 ≤ R^5 := pow_le_pow_of_le_one hR.le hR₁ (by decide)
    apply he.trans
    apply le_trans (b := V₂*τ*R^5)
    · dsimp only [V₂]
      nlinarith only [mul_le_mul_of_nonneg_left h₃ hD₀,mul_le_mul_of_nonneg_left h₆' (mul_nonneg hD₀ hτ)]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [V]; linarith) hτ) (pow_nonneg hR.le 5)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
