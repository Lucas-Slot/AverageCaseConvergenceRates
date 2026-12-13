import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerQuarticImage

/-! Six analytic squares for a nonnegative Wiener residual at a regular
elliptic quartic. The amplitude stays bounded independently of the division norm. -/

noncomputable section
open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem quartic_certificate_pullback (Q : MvPolynomial (Fin 2) ℝ) (A D tail : BidiskWiener)
    (Y : WienerPair) (hY : ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 1/256)
    (hval : ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
      perturbedQuarticValue Q A (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y)=
        perturbedQuarticValue Q A ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z))
    {m : ℕ} {M : ℝ} (hs : LocalSquareFactors (complexPolynomialValue (Q+wienerQuartic (A+D))) 1 0 M m) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ perturbedQuarticValue Q A (z 0,z 1)+wienerEval tail (z 0,z 1))
      (1/4) 0 M m := by
  have hY₀ : ‖Y‖ ≤ 1 := by
    have hz : ‖(1/2:ℝ) • bidiskVariables‖ = 1/2 := by simp [norm_smul,bidiskVariables_norm]
    have hn := norm_add_le (Y-(1/2:ℝ) • bidiskVariables) ((1/2:ℝ) • bidiskVariables)
    rw [sub_add_cancel,hz] at hn
    linarith
  let input (z : Fin 2 → ℂ) : ℂ × ℂ := (2:ℂ) • (z 0,z 1)
  have hi {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ 1/4) : ‖input z‖ ≤ 1/2 := by
    dsimp only [input]
    rw [norm_smul]
    have hh' : ‖(z 0,z 1)‖ ≤ ‖z‖ := max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
    rw [show ‖(2:ℂ)‖=2 by norm_num]
    linarith only [hh',hz]
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![wienerEval Y.1 (input z),wienerEval Y.2 (input z)]
  have he (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1/4) :
      complexPolynomialValue (Q+wienerQuartic (A+D)) (φ z) =
      perturbedQuarticValue Q A (z 0,z 1)+wienerEval tail (z 0,z 1) := by
    have hn := (hi hz).trans (by norm_num : (1/2:ℝ) ≤ 1)
    have h₁ := hval (input z) hn
    rw [perturbedQuarticValue_add] at h₁
    have h₂ : (1/2:ℝ) • input z = (z 0,z 1) := by ext1 <;> simp [input,Complex.real_smul] <;> ring
    rw [h₂] at h₁
    exact h₁
  apply hs.pullback φ
  · intro z hz
    have hz' : input z ∈ ball 0 1 := mem_ball_zero_iff.mpr ((hi hz).trans_lt (by norm_num))
    let L := (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.proj 1)
    have ha : AnalyticAt ℂ input z := ((2:ℂ) • L).analyticAt z
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (wienerEval_analytic Y.1 _ hz').comp ha
    · exact (wienerEval_analytic Y.2 _ hz').comp ha
  · intro z hz
    have hn := (hi hz).trans (by norm_num : (1/2:ℝ) ≤ 1)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact (wienerEval_norm Y.1 hn).trans ((le_max_left ..).trans hY₀)
    · exact (wienerEval_norm Y.2 hn).trans ((le_max_right ..).trans hY₀)
  · intro x hx
    have hz : ‖realSlice x‖ ≤ 1/4 := (norm_realSlice_le x).trans hx
    have heq : input (realSlice x) = (((2*x 0:ℝ):ℂ),((2*x 1:ℝ):ℂ)) := by ext1 <;> simp [input,realSlice]
    obtain ⟨a,ha⟩ := wienerEval_real Y.1 (2*x 0) (2*x 1)
    obtain ⟨b,hb⟩ := wienerEval_real Y.2 (2*x 0) (2*x 1)
    have hy : φ (realSlice x)=realSlice ![a,b] := by
      funext i
      fin_cases i
      · change wienerEval Y.1 (input (realSlice x))=a
        rwa [heq]
      · change wienerEval Y.2 (input (realSlice x))=b
        rwa [heq]
    exact ⟨![a,b],hy,by rw [← hy]; exact (he _ hz).symm⟩

theorem wiener_square_certificate_of_normal_form {tail : BidiskWiener}
    (Q : MvPolynomial (Fin 2) ℝ) (A : BidiskWiener) (hq : Q.totalDegree ≤ 4)
    {h M : ℝ} (hM : 0 ≤ M) (hQ : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ eval x Q ∧ eval x Q ≤ M*‖x‖^4)
    (hsmall : 256*(‖A‖+2*‖tail‖) ≤ h)
    (D : BidiskWiener) (Y : WienerPair) (hD : ‖D‖ ≤ 2*‖tail‖)
    (hY : ‖Y-(1/2:ℝ) • bidiskVariables‖ ≤ 1/256)
    (hval : ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
      perturbedQuarticValue Q A (pairCharacter z hz Y)+wienerQuarticValue D (pairCharacter z hz Y)=
        perturbedQuarticValue Q A ((1/2:ℝ) • z)+wienerEval tail ((1/2:ℝ) • z))
    (hpos : ∀ a b : ℝ, ‖((a:ℂ),(b:ℂ))‖ ≤ 1 →
      0 ≤ (perturbedQuarticValue Q A ((1/2:ℝ) • ((a:ℂ),(b:ℂ))) +
        wienerEval tail ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re) :
    ∃ m ≤ 6, LocalSquareFactors (fun z : Fin 2 → ℂ ↦ perturbedQuarticValue Q A (z 0,z 1)+
      wienerEval tail (z 0,z 1)) (1/4) 0 (81*(16*(M+‖A‖+2*‖tail‖))) m := by
  have hh := quartic_nonnegative_on_image Q A D tail Y hY hval hpos
  have hAD : ‖A+D‖ ≤ ‖A‖+2*‖tail‖ := (norm_add_le ..).trans (add_le_add le_rfl hD)
  obtain ⟨m,hm,hs⟩ := deformed_quartic_factors hq hM (A+D) hQ (by linarith) hh
  refine ⟨m,hm,(quartic_certificate_pullback Q A D tail Y hY hval hs).mono le_rfl ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith

theorem wiener_square_certificate {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) {g P H : WienerPair} {tail : BidiskWiener}
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) (htail : 2*C*‖tail‖ ≤ 1/256)
    (Q : MvPolynomial (Fin 2) ℝ) (A : BidiskWiener) (hq : Q.totalDegree ≤ 4)
    {h M : ℝ} (hM : 0 ≤ M) (hQ : ∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ eval x Q ∧ eval x Q ≤ M*‖x‖^4)
    (hsmall : 256*(‖A‖+2*‖tail‖) ≤ h)
    (hf : HasWienerGradient (perturbedQuarticValue Q A) (g+P)) (hH : HasWienerGradient (wienerEval tail) H)
    (hpos : ∀ a b : ℝ, ‖((a:ℂ),(b:ℂ))‖ ≤ 1 →
      0 ≤ (perturbedQuarticValue Q A ((1/2:ℝ) • ((a:ℂ),(b:ℂ))) +
        wienerEval tail ((1/2:ℝ) • ((a:ℂ),(b:ℂ)))).re) :
    ∃ m ≤ 6, LocalSquareFactors (fun z : Fin 2 → ℂ ↦ perturbedQuarticValue Q A (z 0,z 1)+
      wienerEval tail (z 0,z 1)) (1/4) 0 (81*(16*(M+‖A‖+2*‖tail‖))) m := by

  obtain ⟨D,Y,hD,hY,hval⟩ := wiener_normal_form hC hU hV hbase hPH htail hf hH
  exact wiener_square_certificate_of_normal_form Q A hq hM hQ hsmall D Y hD (hY.trans htail) hval hpos

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
