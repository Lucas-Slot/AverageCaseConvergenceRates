import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticEvenLower
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedSquarefreeNeighborhood

/-! A rejected signed chart has quartic negative part of order the analytic ratio,
uniformly on the unit ball of directions. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_test_radius {L E τ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hsmall : 4*E*τ ≤ 1) (hmacro : 1/L^2 ≤ E*τ^2) : 1/Real.sqrt τ ≤ L/2 := by
  have hs := Real.sqrt_pos.mpr hτ
  have hs₂ := Real.sq_sqrt hτ.le
  have h₁ := (div_le_iff₀ (sq_pos_of_pos hL)).mp hmacro
  have h₂ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hτ.le (sq_nonneg L))
  have h₃ : (2:ℝ)^2 ≤ (L*Real.sqrt τ)^2 := by
    rw [mul_pow,hs₂]
    nlinarith only [h₁,h₂]
  have h₄ : 2 ≤ L*Real.sqrt τ := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) h₃
  apply (div_le_iff₀ hs).mpr
  linarith only [h₄]

theorem TaylorParent.measured_quartic_directional (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) :
    let q := (movingRealRows (realChartValue P.f) 0).2.2
    q 0 ≠ 0 → ∀ v : Fin 2 → ℝ,
      binaryQuarticValue q (v 0) (v 1) = directionalCoeff p (realSlice v) 4 := by
  intro q hq v
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hx : ‖(0 : Fin 2 → ℝ)‖ < (P.L : ℝ) := by simpa using P.radius_pos
  have hc := P.measured_quartic_near hx (hz.symm ▸ hp) hq (by rfl : (0:ℝ) ≤ 0)
    (by simp [q])
  have he : realBinaryRow p 4 = binaryQuarticPolynomial q := by
    ext i
    have H := norm_eq_zero.mp (le_antisymm (hc i) (norm_nonneg _))
    exact sub_eq_zero.mp (by simpa only [coeff_sub] using H)
  rw [← binaryQuarticPolynomial_value,← he,quarticAtPoint_eval]
  exact fourthTaylorRow_eval p v

theorem binaryQuartic_bound_of_norm {q : Fin 5 → ℝ} (hq : q 0 ≠ 0) {W : ℝ} (hnorm : ‖q‖ ≤ W)
    (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : |binaryQuarticValue q (v 0) (v 1)| ≤ 5*W := by
  let Q := binaryQuarticPolynomial q
  have hd : Q.natDegree = 4 := binaryQuarticPolynomial_degree hq
  have hW := (norm_nonneg q).trans hnorm
  have hc (i : ℕ) : ‖Q.coeff i‖ ≤ W := by
    by_cases hi : i < 5
    · let k : Fin 5 := ⟨i,hi⟩
      change ‖(binaryQuarticPolynomial q).coeff k‖ ≤ W
      rw [binaryQuarticPolynomial_coeff]
      exact (norm_le_pi_norm q k.rev).trans hnorm
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 4 < i)),norm_zero]
      exact hW
  have H := eval_quartic_error Q hd.le hW hc v
  rw [show Q = binaryQuarticPolynomial q from rfl,binaryQuarticPolynomial_value] at H
  exact H.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg v) hv))

theorem binaryQuartic_almost_nonnegative {q : Fin 5 → ℝ} {ε : ℝ} 
    (h : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → -ε ≤ binaryQuarticValue q (v 0) (v 1)) (x y : ℝ) :
    -ε*max 1 ((|x|+|y|)^4) ≤ binaryQuarticValue q x y := by
  let s := max 1 (|x|+|y|)
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left ..)
  have hxy : |x|+|y| ≤ s := le_max_right ..
  have h₄ : s^4 = max 1 ((|x|+|y|)^4) := by
    rcases le_total (|x|+|y|) 1 with h | h
    · simp [s,max_eq_left h,max_eq_left (pow_le_one₀ (by positivity) h : (|x|+|y|)^4 ≤ 1)]
    · simp [s,max_eq_right h,max_eq_right (one_le_pow₀ h : 1 ≤ (|x|+|y|)^4)]
  let v : Fin 2 → ℝ := ![x/s,y/s]
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · change |x/s| ≤ 1
      rw [abs_div,abs_of_pos hs,div_le_one hs]
      linarith only [hxy,abs_nonneg y]
    · change |y/s| ≤ 1
      rw [abs_div,abs_of_pos hs,div_le_one hs]
      linarith only [hxy,abs_nonneg x]
  have H := mul_le_mul_of_nonneg_left (h v hv) (pow_nonneg hs.le 4)
  change s^4*(-ε) ≤ s^4*binaryQuarticValue q (x/s) (y/s) at H
  rw [← binaryQuarticValue_homogeneous,show s*(x/s)=x by field_simp,show s*(y/s)=y by field_simp,
    h₄,mul_comm _ (-ε)] at H
  exact H

theorem signed_quartic_negative_part {M t Q G Z W : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) :
    ∃ B₀ C ε K : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < K ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
      τ ≤ ε → q 0 ≠ 0 → ‖q‖ ≤ W →
      (∀ X Y : ℝ, -(K*τ)*max 1 ((|X|+|Y|)^4) ≤ binaryQuarticValue q X Y) ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,D,hB₀,hC,hD,Hstop⟩ :=
    signed_target_bounds hM ht hQ hG hZ (W := 5*W) (by positivity)
  obtain ⟨E,ε₀,hE,hε₀,Hparent⟩ := signed_vertex_parent hM ht hG hZ hC (X := 1) zero_le_one
  let ε := min ε₀ (min 1 (1/(4*E)))
  let K := 2*D+2*E
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨B₀,C,ε,K,hB₀,hC,lt_min hε₀ (lt_min zero_lt_one (by positivity)),hK,?_⟩
  intro h d a δ c B R H J V ha hδ x U F P S r j A hr hj hA e hPr he hA' τ q hτε hq hnorm
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ := hτε.trans ((min_le_right ..).trans (min_le_left 1 (1/(4*E))))
  have hτ₂ := hτε.trans ((min_le_right ..).trans (min_le_right 1 (1/(4*E))))
  have heτ : 4*E*τ ≤ 1 := by
    simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < 4*E)).mp hτ₂
  obtain ⟨T,hT,_,htail,hmacro,_⟩ := Hparent S hr hj hA e he hA' (hτε.trans (min_le_left ..))
  obtain ⟨p,hp⟩ := T.family.analytic 0 (mem_closedBall_zero_iff.mpr (by simp))
  have hqT : (movingRealRows (realChartValue T.f) 0).2.2 = q := by rw [hT]
  have hdir (v : Fin 2 → ℝ) : binaryQuarticValue q (v 0) (v 1) = directionalCoeff p (realSlice v) 4 := by
    rw [← hqT]
    exact T.measured_quartic_directional hp (hqT.symm ▸ hq) v
  obtain Hlow | Hcert := Hstop S hr hj hA e hPr he hA' hτ₁ p (hT ▸ hp)
    (fun v hv ↦ (hdir v ▸ binaryQuartic_bound_of_norm hq hnorm v hv))
  · left
    apply binaryQuartic_almost_nonnegative
    intro v hv
    rw [hdir]
    have h₀ := (le_abs_self _).trans (Hlow.1 (0:Fin 5) v hv)
    have h₂ := (le_abs_self _).trans (Hlow.1 (2:Fin 5) v hv)
    have htail' : 2 * T.K / (T.L : ℝ)^2 ≤ (2 * E) * τ^2 := by
      convert mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
    simpa only [K, neg_mul] using
      T.quartic_lower_ratio hp hτ hτ₁ hD.le (quartic_test_radius T.radius_pos hτ heτ hmacro)
        htail' v hv h₀ h₂
  · exact Or.inr Hcert

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
