import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredLinePairCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellDiskJets

/-! Failure of the original certificate implies the signed chord and slope windows.
The comparison radius is chosen from the true minimizer and the Taylor error. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_small_parent_scale {D E α S : ℝ} (hD : 0 ≤ D) (hE : 0 < E)
    (hα : 0 < α) (hS : 0 < S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {τ u L : ℝ}, 0 < τ → τ ≤ ε → 0 ≤ u → u^5 ≤ E*τ →
      0 < L → 1/L^2 ≤ D*τ^2 → u ≤ α ∧ S ≤ L/2 := by
  let ε := min (α^5/E) (1/(2*S*(1+D)))
  have hD' : 0 < 1+D := by linarith
  refine ⟨ε,lt_min (by positivity) (by positivity),?_⟩
  intro τ u L hτ hτε hu hu' hL hr
  have H := (le_div_iff₀ hE).mp (hτε.trans (min_le_left ..))
  have hu₅ : u^5 ≤ α^5 := by linarith only [hu',H]
  have hq : (1/L)^2 ≤ ((1+D)*τ)^2 := by
    rw [div_pow,one_pow]
    nlinarith only [hr,sq_nonneg τ,mul_nonneg hD (sq_nonneg τ),mul_nonneg (sq_nonneg D) (sq_nonneg τ)]
  have hlow := (div_le_iff₀ hL).mp ((sq_le_sq₀ (by positivity) (by positivity)).mp hq)
  have hhi := (le_div_iff₀ (by positivity : 0 < 2*S*(1+D))).mp (hτε.trans (min_le_right ..))
  refine ⟨le_of_not_gt (fun h ↦ hu₅.not_gt (pow_lt_pow_left₀ h hα.le (by decide))),?_⟩
  apply le_of_mul_le_mul_right (a := (1+D)*τ) _ (mul_pos hD' hτ)
  linarith only [hlow,hhi]

theorem elliptic_failed_chord_windows {P₀ D E : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) (hE : 0 < E) :
    ∃ A W ε K : ℝ, 1 ≤ A ∧ 1 ≤ W ∧ 0 < ε ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k v : ℂ), ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      ‖v‖^5 ≤ E*τ → (∀ z : ℂ, ‖z-v‖ ≤ 1 → ellipticParentValue P v ≤ ellipticParentValue P z) →
      (¬∃ s ≤ 7, LocalSquareFactors P.f (P₀/4) 0 K s) →
      let r := max ‖v‖ (A*Real.sqrt τ)
      0 < r ∧ r ≤ 1/4 ∧ ‖c‖*‖v‖ ≤ W*τ*r^2 ∧ ‖H‖ ≤ W*τ*r^2 ∧
        |normSq v-a| ≤ W*τ*r^2 ∧ ‖l‖ ≤ W*τ*r^3 := by
  obtain ⟨b,L,ε₀,K,hb,hL,hε₀,hK,cert⟩ := elliptic_centered_linepair_certificate hP hD
  let b₀ := b+1
  let d₀ := ellipticRadialError D+ellipticFixedChordConstant b₀ D
  let A := max 1 d₀
  let c₁ := ellipticChordErrorConstant D
  let B₁ := max (3010560000*(c₁+3*c₁^2)) (768*L)
  let W₀ := 5*B₁+c₁+3*c₁^2+16*L+D
  let W := 1+10*W₀+8*(93440*D)
  have hA : 1 ≤ A := le_max_left ..
  have hA₀ := zero_lt_one.trans_le hA
  have hL₀ := zero_lt_one.trans_le hL
  have hD₀ := zero_lt_one.trans_le hD
  have hb₀ : 1 ≤ b₀ := by dsimp [b₀]; linarith
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁,ellipticChordErrorConstant,ellipticTailConstant]; positivity
  have hB₁ : 0 ≤ B₁ := le_max_of_le_right (by positivity)
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have hW : 1 ≤ W := by dsimp only [W]; linarith only [hW₀,hD]
  obtain ⟨ε₁,hε₁,small⟩ := elliptic_small_parent_scale hD₀.le hE
    (by positivity : 0 < (4*L)⁻¹) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 12801) (le_max_left 12801 (129*b₀)))
  let C := 1+16*A^2+c₁^2+8*L
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := min ε₀ (min ε₁ C⁻¹)
  refine ⟨A,W,ε,K,hA,hW,lt_min hε₀ (lt_min hε₁ (inv_pos.mpr hC)),hK,?_⟩
  intro P p hp τ hτ hτε hr hk hlow h₅ d a l H c T k v hH hc hT hk' hjet huv hmin hfail r
  have hbudget := (le_div_iff₀ hC).mp (by simpa only [one_div] using hτε.trans ((min_le_right ..).trans (min_le_right ..)) : τ ≤ 1/C)
  dsimp only [C] at hbudget
  have haτ : 0 ≤ A^2*τ := by positivity
  have hcτ : 0 ≤ c₁^2*τ := by positivity
  have hlτ : 0 ≤ L*τ := by positivity
  have hτ₁ : τ ≤ 1 := by linarith only [hbudget,haτ,hcτ,hlτ]
  have hcut : L*τ ≤ 1/8 := by linarith only [hbudget,haτ,hcτ,hτ.le]
  have hsm : c₁^2*τ ≤ 1 := by linarith only [hbudget,haτ,hlτ,hτ.le]
  obtain ⟨hv,hM⟩ := small hτ (hτε.trans ((min_le_right ..).trans (min_le_left ..))) (norm_nonneg _) huv P.radius_pos hr
  have hvb := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (by simpa only [one_div] using hv : ‖v‖ ≤ 1/(4*L))
  have hvL : L*‖v‖ ≤ 1 := by linarith only [hvb,mul_nonneg hL₀.le (norm_nonneg v)]
  have hv₄ : ‖v‖ ≤ 1/4 := by nlinarith only [hvb,le_mul_of_one_le_left (norm_nonneg v) hL]
  have hts := Real.sq_sqrt hτ.le
  have hsq : (A*Real.sqrt τ)^2 ≤ (1/4:ℝ)^2 := by
    rw [mul_pow,hts]
    linarith only [hbudget,hcτ,hlτ,hτ.le]
  have hr₄ : r ≤ 1/4 := max_le hv₄ ((sq_le_sq₀ (by positivity) (by norm_num)).mp hsq)
  have hls : A*Real.sqrt τ ≤ r := le_max_right ..
  have hr₀ := (mul_pos hA₀ (Real.sqrt_pos.mpr hτ)).trans_le hls
  have hsq' := pow_le_pow_left₀ (mul_nonneg hA₀.le (Real.sqrt_nonneg τ)) hls 2
  rw [mul_pow,hts] at hsq'
  have hτr : τ ≤ r^2 := (le_mul_of_one_le_left hτ.le (one_le_pow₀ hA)).trans hsq'
  have hcost : d₀*τ ≤ 2*r^2 := by
    have H := (le_max_right 1 d₀).trans (le_self_pow₀ hA (by decide : 2 ≠ 0))
    linarith only [mul_le_mul_of_nonneg_right H hτ.le,hsq',sq_nonneg r]
  have hhT : ‖T‖ ≤ D*τ := hT.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁] : τ^2 ≤ τ) hD₀.le)
  obtain ⟨hcv,hH',ha,hl⟩ := elliptic_parent_disk_jet_windows P hp d a l H c T k v (closedBall 0 b)
    hr₀ (hr₄.trans (by norm_num)) hb₀ hτ.le hτr hD₀.le hsm hL₀.le (le_max_left ..) hH hc hT hk'
    (le_trans (by linarith only [hv₄,hr₄] : ‖v‖+64*(200*r) ≤ 12801)
      ((le_max_left 12801 (129*b₀)).trans hM))
    ((le_max_right ..).trans hM) hk h₅ hjet (fun z hz ↦ hmin z (by linarith only [hz,hr₄])) hcost
    (fun z hz ↦ (norm_sub_le ..).trans (by dsimp only [b₀]; linarith only [mem_closedBall_zero_iff.mp hz,hv₄]))
    hcut (fun ⟨n,m,hn,hm,hpair⟩ ↦ hfail (cert P hp hτ (hτε.trans (min_le_left ..)) hr hk hlow h₅
      d a l H c T k hc hhT hk' hjet n m v hn hm hvL hpair))
  have hWW : W₀ ≤ W := by dsimp only [W]; linarith
  have hWW' : 9*W₀+8*(93440*D) ≤ W := by dsimp only [W]; linarith
  have hmul {x y : ℝ} (h : x ≤ y) (j : ℕ) : x*τ*r^j ≤ y*τ*r^j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hτ.le) (pow_nonneg hr₀.le _)
  exact ⟨hr₀,hr₄,hcv.trans (hmul hWW 2),hH'.trans (hmul hWW 2),ha.trans (hmul hWW 2),hl.trans (hmul hWW' 3)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
