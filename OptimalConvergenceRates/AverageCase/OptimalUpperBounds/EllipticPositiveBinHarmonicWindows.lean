import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPositiveBinTwoLineBounds

/-! Improved harmonic widths from the signed chord test and exact certificate failure
on the same Taylor parent, with a fixed comparison-to-conic radius ratio. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_positive_bin_harmonic_windows {b b₀ D E A L : ℝ} (hb : 16 ≤ b) (hb₀ : 1 ≤ b₀)
    (hD : 1 ≤ D) (hE : 0 < E) (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 4*b ≤ (P.L:ℝ)/2 → ∀ {R τ : ℝ}, 0 < R → A*R ≤ 1 →
      0 < τ → τ ≤ ε → τ ≤ (A*R)^2 → R^5 ≤ E*τ →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 → ∀ (d : ℝ) (l H c T k v : ℂ) (Ω : Set ℂ),
      ‖v‖ ≤ A*R → ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      ‖v‖+64*(200*(A*R)) ≤ (P.L:ℝ)/2 → 129*b₀ ≤ (P.L:ℝ)/2 →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial (R^2) l H c T k z) →
      (∀ z : ℂ, ‖z-v‖ ≤ 4*(A*R) → ellipticParentValue P v ≤ ellipticParentValue P z) →
      (ellipticRadialError D+ellipticFixedChordConstant b₀ D)*τ ≤ 2*(A*R)^2 →
      (∀ z ∈ Ω, ‖z-v‖ ≤ b₀) →
      (¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ Ω,
        L*τ*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ ellipticParentValue P z-ellipticParentValue P v) →
      ¬ LocalSquareFactors P.f (b/64) 0 (K+max 0 d) 4 →
      R/2 ≤ ‖v‖ ∧
        ∀ j : Fin 4, ‖ellipticTaylorHarmonics l H c k j‖ ≤ C*τ*R^(3-j.val)*min 1 (τ/R^4) := by
  let c₁ := ellipticChordErrorConstant D
  let B₁ := max (3010560000*(c₁+3*c₁^2)) (768*L)
  let W₀ := 5*B₁+c₁+3*c₁^2+16*L+D
  let W := W₀+(9*W₀+8*(93440*D))+D
  let B := W*(1+A^3+2*A^2)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁,ellipticChordErrorConstant,ellipticTailConstant]; positivity
  have hB₁ : 0 ≤ B₁ := le_max_of_le_right (by positivity)
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨ε,C,K,hε,hC,hK,windows⟩ := elliptic_parent_failed_harmonic_windows hb hD
    (by positivity : 0 < E+A^2) hB
  let X := 1+W*A^2+c₁^2+L
  have hX : 0 < X := by dsimp only [X]; positivity
  let δ := (32*X)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨min 1 (min ε δ),C,K,lt_min zero_lt_one (lt_min hε hδ),hC,hK,?_⟩
  intro P p hp hPL R τ hR hAR hτ hτε hτR hRτ h₅ h₆ d l H c T k v Ω hv hH hc hT hk hPr hPr' hjet hmin hcost hΩ hlines hfail
  have hτ₁ := hτε.trans (min_le_left ..)
  have hτδ := hτε.trans ((min_le_right ..).trans (min_le_right ..))
  change τ ≤ (32*X)⁻¹ at hτδ
  rw [←one_div,le_div_iff₀ (by positivity)] at hτδ
  dsimp only [X] at hτδ
  have hwτ : 0 ≤ W*τ*A^2 := by positivity
  have hcτ : 0 ≤ c₁^2*τ := by positivity
  have hlτ : 0 ≤ L*τ := by positivity
  have hs₁ : c₁^2*τ ≤ 1 := by linarith only [hτδ,hwτ,hlτ,hτ.le]
  have hs₂ : L*τ ≤ 1/8 := by linarith only [hτδ,hwτ,hcτ,hτ.le]
  have hs₃ : W*τ*A^2 ≤ 1/2 := by linarith only [hτδ,hlτ,hcτ,hτ.le]
  have hR₁ := (le_mul_of_one_le_left hR.le hA).trans hAR
  obtain ⟨hcv,hH',ha,hl⟩ := elliptic_parent_disk_jet_windows P hp d (R^2) l H c T k v Ω
    (mul_pos hA₀ hR) hAR hb₀ hτ.le hτR hD₀ hs₁ hL hv hH hc hT hk hPr hPr' h₆ h₅ hjet hmin hcost hΩ hs₂ hlines
  have hWW : W₀ ≤ W := by dsimp only [W]; linarith only [hW₀,hD₀]
  have hWW' : 9*W₀+8*(93440*D) ≤ W := by dsimp only [W]; linarith only [hW₀,hD₀]
  have hDW : D ≤ W := by dsimp only [W]; linarith only [hW₀,hD₀]
  have hdom (j : ℕ) {x y : ℝ} (h : x ≤ y) : x*τ*(A*R)^j ≤ y*τ*(A*R)^j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hτ.le) (by positivity)
  obtain ⟨hv',hh⟩ := elliptic_two_line_scaled_modes hR hA₀.le hW hτ.le hs₃ (ha.trans (hdom 2 hWW))
    (hl.trans (hdom 3 hWW')) (hH'.trans (hdom 2 hWW)) (hcv.trans (hdom 2 hWW))
    (hk.trans (mul_le_mul_of_nonneg_right hDW hτ.le))
  refine ⟨hv',windows P hp hPL hR hR₁ hτ (hτε.trans ((min_le_right ..).trans (min_le_left ..)))
    ?_ ?_ h₅ ?_ d l H c T k hT hjet hh hfail⟩
  · nlinarith only [hτR,mul_nonneg hE.le (sq_nonneg R)]
  · nlinarith only [hRτ,mul_nonneg (sq_nonneg A) hτ.le]
  · exact h₆.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁] : τ^2 ≤ τ) hD₀)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
