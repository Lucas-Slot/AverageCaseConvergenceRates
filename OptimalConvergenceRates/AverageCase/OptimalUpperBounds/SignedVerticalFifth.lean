import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthWindowCosts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts

/-! The vertical signed axis tests an ordinary physical fifth derivative at
the original flag. Its physical direction is `(e,1)` for every shear `e`. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signed_vertical_fifth {δ B t M Q H G Z : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {j A : ℝ} (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      let f := realChartValue (S.signedProfile P.threshold_pos hj A e)
      let q := (movingRealRows f 0).2.2
      let v : Fin 2 → ℝ := ![e,1]
      a ≤ 1 → P.r/a ≤ 1 → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      (P.r/a)/(Real.sqrt A*j^3) ≤ η → leading.val ≤ q 0 → ‖q‖ ≤ 24 →
      ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*P.r → V₀ ≤ V' →
        3+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
        |unitWellCoeff (realChartValue S.b) 0 v 0 5|+a*|unitWellCoeff (realChartValue S.b) 0 v 0 4|+
          (P.r/a)^2+a*P.r ≤ D*(Real.sqrt A*j^2) := by
  obtain ⟨B₀,C,b₁,hB₀,hC,hb₁,Hdisk⟩ :=
    signed_well_derivatives hM ht hQ hG hZ (W := 120) (by norm_num)
  obtain ⟨M₁,K,ε,hM₁,hK,hε,Hdisk'⟩ := Hdisk (P₀ := 0) le_rfl
  let b := max M₁ K
  have hb : 0 < b := hM₁.trans_le (le_max_left ..)
  let η := min ε 1/C
  refine ⟨η,max (2*B) ((δ^2/2)*max (M*B₀) (2*H^2)),b*C+b*Z+2*G/C,
    div_pos (lt_min hε zero_lt_one) hC,by positivity,?_⟩
  intro h d a c R J V ha hδ p U F P S j A hj hA e f q v ha₁ hσ he hZ' hratio hlead hq
    R' V' y N hR' hV' hN hy hfail
  let τ := C*(P.r/a)/(Real.sqrt A*j^3)
  have hr := P.threshold_pos
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτeq : C*(P.r/(a*j))/(Real.sqrt A*j^2) = τ := by dsimp only [τ]; ring
  have hsmall : τ ≤ min ε 1 := by
    calc τ = ((P.r/a)/(Real.sqrt A*j^3))*C := by dsimp only [τ]; ring
         _ ≤ η*C := mul_le_mul_of_nonneg_right hratio hC.le
         _ = _ := div_mul_cancel₀ _ hC.ne'
  obtain ⟨w,hw,_,hfour⟩ := S.signed_bin_fourth_bounds_of_ne_zero P.threshold_pos hj hA e hM ht (leading.property.trans_le hlead).ne' hq
  rcases Hdisk' S P.threshold_pos hj hA e rfl he hZ' (hsmall.trans (min_le_left ..)) w hw hfour with
    ⟨_,_,_,hlow,hfifth⟩ | ⟨m,hm,hcap⟩
  · let u : Fin 2 → ℝ := ![0,1]
    have hu : u 0^2+u 1^2=1 := by norm_num [u]
    have hdir (k : ℕ) : |vertexJets f u (vertexNormal u) k 0 0| ≤ ‖iteratedFDeriv ℝ k f 0‖ :=
      (norm_le_pi_norm (vertexJets f u (vertexNormal u) k 0) 0).trans
        (vertexRows_norm (vertexFrame_norm hu).1 (vertexFrame_norm hu).2 _)
    have hzero : (0 : Fin 2 → ℝ) ∈ closedBall 0 0 := mem_closedBall_self le_rfl
    have h₄ := (hdir 4).trans ((hlow 4 (by decide) 0 hzero).trans (le_max_left M₁ K))
    have h₅ := (hdir 5).trans ((hfifth 0 hzero).trans (mul_le_mul_of_nonneg_right (le_max_right M₁ K) hτ.le))
    have Hf := common_signed_fifth_cost S hj hA e u (by linarith only [he,abs_nonneg e] : j ≤ G)
      hb.le hC ha₁ hσ hZ' (hτeq.le.trans (hsmall.trans (min_le_right ..))) h₄ (hτeq.symm ▸ h₅)
    have heq : signedFifthDirection j e u = v := by
      ext i
      fin_cases i <;> simp [signedFifthDirection,u,v]
    simpa only [heq] using Hf
  · apply (hfail ?_).elim
    refine ⟨0,_,le_rfl,hy,by omega,hcap.mono hR' (le_trans (max_le_max_left _ ?_) hV')⟩
    exact mul_le_mul_of_nonneg_right (signed_parent_factor_bound ha ha₁)
      ((by positivity : 0 ≤ 2*H^2).trans (le_max_right ..))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
