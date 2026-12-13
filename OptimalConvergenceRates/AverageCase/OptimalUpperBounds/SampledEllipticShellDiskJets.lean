import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRadialComparison
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSlope
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSlopeRemainder

/-! Slope, radial and angular restrictions at a minimizing point of the same
Taylor parent after failure of the two-line bound on the fixed working disk. -/

noncomputable section

open Set Metric Complex Finset Filter Topology
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_disk_jet_windows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R b τ D L : ℝ} (Ω : Set ℂ)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hτR : τ ≤ R^2)
    (hD : 0 ≤ D) (hsmall : ellipticChordErrorConstant D^2*τ ≤ 1) (hL₀ : 0 ≤ L)
    (hv : ‖v‖ ≤ R) (hH : ‖H‖ ≤ D*τ) (hc : ‖c‖ ≤ D*τ) (hT : ‖T‖ ≤ D*τ^2) (hk : ‖k‖ ≤ D*τ)
    (hL : ‖v‖+64*(200*R) ≤ (P.L : ℝ)/2) (hL' : 129*b ≤ (P.L : ℝ)/2)
    (hK : 2*P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖ ≤ 4*R → ellipticParentValue P v ≤ ellipticParentValue P z)
    (hcost : (ellipticRadialError D + ellipticFixedChordConstant b D)*τ ≤ 2*R^2)
    (hΩ : ∀ z ∈ Ω, ‖z-v‖ ≤ b) (hcut : L*τ ≤ 1/8)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ Ω,
      L*τ*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ ellipticParentValue P z-ellipticParentValue P v) :
    let C := ellipticChordErrorConstant D
    let B := max (3010560000*(C+3*C^2)) (768*L)
    let W := 5*B+C+3*C^2+16*L+D
    ‖c‖*‖v‖ ≤ W*τ*R^2 ∧ ‖H‖ ≤ W*τ*R^2 ∧
      |Complex.normSq v-a| ≤ W*τ*R^2 ∧ ‖l‖ ≤ (9*W+8*(93440*D))*τ*R^3 := by
  intro C B W
  have hC : 0 ≤ C := by dsimp [C, ellipticChordErrorConstant, ellipticTailConstant]; positivity
  have hB : 0 ≤ B := le_max_of_le_left (by positivity)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR₂ : R^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hR₁ hR.le, hR₁]
  have hτ₁ := hτR.trans hR₂
  have hDD : D ≤ 93440*D := by linarith only [hD]
  have htR : ‖T‖ ≤ D*τ*R^2 := hT.trans (by
    rw [sq τ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hτR (mul_nonneg hD hτ))
  have ht : ‖T‖ ≤ D*τ := htR.trans (mul_le_of_le_one_right (mul_nonneg hD hτ) hR₂)
  obtain ⟨⟨hc₁,hH₁⟩,hs⟩ := elliptic_parent_disk_windows P hp d a l H c T k v Ω hR hR₁ hb hτ
    hτR hD hsmall hL₀ hv hH hc ht hk hL hL' hK h₅ hjet hmin hcost hΩ hcut hfail
  let S := Complex.normSq v-a
  let E := 2*B+(C+3*C^2)+16*L
  change |2*S+(T*v).re| ≤ E*τ*R^2 at hs
  have hTv : |(T*v).re| ≤ D*τ*R^2 := (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.trans hR₁)).trans htR)
  have hS : |S| ≤ W*τ*R^2 := calc
    |S| ≤ 2*|S| := by linarith only [abs_nonneg S]
    _ = |2*S| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ |2*S+(T*v).re| + |(T*v).re| := by
      simpa only [add_sub_cancel_right] using abs_sub (2*S+(T*v).re) (T*v).re
    _ ≤ E*τ*R^2+D*τ*R^2 := add_le_add hs hTv
    _ = (E+D)*τ*R^2 := by ring
    _ ≤ W*τ*R^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hτ
      dsimp only [W,E]
      linarith only [hB]
  have hW₃ : 3*B ≤ W := by dsimp only [W]; linarith only [hB, hC, sq_nonneg C, hL₀, hD]
  have hc' : ‖c‖*‖v‖ ≤ W*τ*R^2 := hc₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((by linarith only [hB] : B ≤ 3*B).trans hW₃) hτ) (sq_nonneg _))
  have hH' : ‖H‖ ≤ W*τ*R^2 := hH₁.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hW₃ (mul_nonneg hτ (sq_nonneg R)))
  refine ⟨hc', hH', hS, ?_⟩
  apply elliptic_centered_slope_window hR.le hR₁ hτ hτR hW (mul_nonneg (by norm_num : (0:ℝ)≤93440) hD)
    hv hH' hc' (hT.trans (mul_le_mul_of_nonneg_right hDD (sq_nonneg τ)))
    (hk.trans (mul_le_mul_of_nonneg_right hDD hτ)) hS
    (B := 93440*D*τ*R^4)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ R 3]
    exact mul_le_of_le_one_right (pow_nonneg hR.le _) hR₁
  · intro w hw
    have hn : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
    have htail := (elliptic_parent_laurent_tail P hp v (by positivity : 0 < 200*R) hL (mul_nonneg hD hτ) h₅).2
    have hZ := (htail w hn (by linarith only [hw]) (by rw [norm_inv, hw]; norm_num)
      0 (mem_ball_self (by positivity))).1
    have hA : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0 :=
      hZ.comp (analyticAt_const.prod analyticAt_id)
    have hlocal : IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) (show 0<4*R by positivity)] with q hq
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hmin (v+(q:ℂ)*w) (by
        simpa [norm_mul,hw] using (mem_ball_zero_iff.mp hq).le)
    have hstat := (elliptic_centered_parent_stationarity P p d a l H c T k v w hw hjet hlocal hA).1
    rw [eq_neg_of_add_eq_zero_left hstat, abs_neg]
    apply (Complex.abs_re_le_norm _).trans
    apply elliptic_parent_gradient_remainder P hp v w hR hR₁ hτ hτ₁ hD hv hw _ hK h₅
    linarith only [hL, norm_nonneg v, hR.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
