import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! Gaussian bounds for the failure of the local square height itself.
The preceding scale is determined from the height threshold. -/

noncomputable section
open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem form_norm_on_bw_ball {n D : ℕ} (G : Form n D) (hG : G.bwNorm ≤ 2) :
    ‖G‖ ≤ 2*Form.coefficientRadiusBound n D := by
  apply (pi_norm_le_iff_of_nonneg (by have := Form.coefficientRadiusBound_pos n D; positivity)).mpr
  intro i
  have hh : ‖G i‖ ≤ G.coeffL1 := Finset.single_le_sum (s := univ) (f := fun a ↦ |G a|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  exact hh.trans (G.coeffL1_le_bwNorm_mul_coefficientRadiusBound.trans (mul_le_mul_of_nonneg_right hG (Form.coefficientRadiusBound_pos ..).le))

theorem chart_height_incidence {k d : ℕ} (hd : 3 ≤ 2*d) :
    let n := 3+k
    ∃ (L : NNReal) (c B D J : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < D ∧ 0 < J ∧
      ∀ {r : ℝ}, 0 < r → r ≤ (L:ℝ)/2 →
      (∀ G : Form (n+1) (2*d), G.bwNorm ≤ 2 → ¬localHeightFails G (c*r) (D*r^4) B (n+7)) ∧
      law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧ localHeightFails G (c*r) 0 B (n+7)} ≤
        ENNReal.ofReal (J*r^14) ∧
      (∀ a, r ≤ a → a ≤ 1 → law (n+1) (2*d) {G | G.bwNorm ≤ 2 ∧
        localHeightFails G (c*r) (D*r^5/a) B (n+7)} ≤ ENNReal.ofReal (J*r^14*a^14)) := by
  intro n
  obtain ⟨L,K,c,B,D,hL,hL₁,hK,hc,hc₁,hB,hD,H⟩ := projective_stopping_heights n d (by dsimp [n]; omega)
  let F := 2*Form.coefficientRadiusBound (n+1) (2*d)
  have hF : 0 ≤ F := by dsimp [F]; have := Form.coefficientRadiusBound_pos (n+1) (2*d); positivity
  obtain ⟨J,hJ,hinc⟩ := stationary_flag_incidence (h := k) hd hF (X := 1) zero_le_one hK.le hc hB
  let M := max B D
  have hM : 0 < M := hD.trans_le (le_max_right ..)
  refine ⟨L,c,B,M,J,hL,hL₁,hc,hc₁,hB,hM,hJ,?_⟩
  intro r hr hrL
  have hr₁ : r ≤ 1 := by have : (L:ℝ) ≤ 1 := hL₁; linarith
  constructor
  · rintro G hG ⟨x,hx,hfail⟩
    obtain ⟨P,hf,hPK,hpr,hs⟩ := H hr hrL G hG x hx
    rw [← hf] at hfail
    apply hfail
    rcases hs with h | ⟨T,ht,h⟩ | ⟨j,T,hj,ht,h⟩
    · exact h.mono (by positivity)
    · apply h.mono
      have ha := (planarShellScale_bounds ht hc).1
      rw [hpr] at ha
      apply (div_le_iff₀ (hr.trans_le ha)).mpr
      calc D*r^5 = D*r^4*r := by ring
           _ ≤ M*r^4*planarShellScale P T c := mul_le_mul
             (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _)) ha hr.le (by positivity)
    · exact h.mono (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
  constructor
  · have hh := hinc r 1 hr hr₁ le_rfl
    simp only [one_pow,mul_one] at hh
    apply le_trans _ hh
    apply measure_mono
    rintro G ⟨hG,x,hx,hfail⟩
    obtain ⟨P,hf,hPK,hpr,hs⟩ := H hr hrL G hG x hx
    rw [← hf] at hfail
    refine ⟨form_norm_on_bw_ball G hG,?_⟩
    rcases hs with h | ⟨T,ht,h⟩ | ⟨j,T,hj,ht,h⟩
    · exact (hfail h).elim
    · exact ⟨x,P,2,T,hx,hf,hPK.le,hpr.le,ht,fun _ ↦ min_le_left ..⟩
    · exact ⟨x,P,j,T,hx,hf,hPK.le,hpr.le,ht,fun he ↦ by omega⟩
  · intro a hra ha₁
    have ha := hr.trans_le hra
    apply le_trans _ (hinc r a hr hra ha₁)
    apply measure_mono
    rintro G ⟨hG,x,hx,hfail⟩
    obtain ⟨P,hf,hPK,hpr,hs⟩ := H hr hrL G hG x hx
    rw [← hf] at hfail
    refine ⟨form_norm_on_bw_ball G hG,?_⟩
    rcases hs with h | ⟨T,ht,h⟩ | ⟨j,T,hj,ht,h⟩
    · exact (hfail (h.mono (by positivity))).elim
    · refine ⟨x,P,2,T,hx,hf,hPK.le,hpr.le,ht,fun _ ↦ ?_⟩
      by_contra! hbig
      have hscale := (planarShellScale_bounds ht hc).2.2.2.1
      have hab := hbig.le.trans hscale
      apply hfail (h.mono ?_)
      exact (div_le_div_of_nonneg_left (mul_nonneg hD.le (pow_nonneg hr.le _)) ha hab).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _)) ha.le)
    · exact ⟨x,P,j,T,hx,hf,hPK.le,hpr.le,ht,fun he ↦ by omega⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
