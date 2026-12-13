import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedFifthTransport

/-! Transporting the measured fourth in its exact signed direction.
The error from the center displacement is controlled directly by the
bounded fifth derivative of the physical stationary parent. -/

noncomputable section

open Set Metric Complex Finset
open scoped ContDiff
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem signedFifthDirection_bound {j e : ℝ} (hj : 0 ≤ j) (x : Fin 2 → ℝ) :
    ‖signedFifthDirection j e x‖ ≤ (1+j+|e|)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change |j*x 0+e*x 1| ≤ _
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg hj]
    calc _ ≤ j*‖x‖+|e| * ‖x‖ := by gcongr <;> exact norm_le_pi_norm x _
         _ ≤ _ := by linarith only [norm_nonneg x]
  · change |x 1| ≤ _
    exact (norm_le_pi_norm x 1).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg e]))

theorem pure_well_lipschitz (k : ℕ) {f : (Fin 2 → ℝ) → ℝ} {D : Set (Fin 2 → ℝ)} (hD : Convex ℝ D)
    (hf : ∀ z ∈ D, AnalyticAt ℝ f z) {M : ℝ} (hM : ∀ z ∈ D, ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ M)
    {x y : Fin 2 → ℝ} (hx : x ∈ D) (hy : y ∈ D) (u : Fin 2 → ℝ) :
    |unitWellCoeff f x u 0 k-unitWellCoeff f y u 0 k| ≤ M*‖x-y‖*‖u‖^k := by
  have H := hD.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hf z hz).contDiffAt.differentiableAt_iteratedFDeriv
    (by simp : (k : WithTop ℕ∞) < ω)) (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hM z hz) hy hx
  let A := iteratedFDeriv ℝ k f x-iteratedFDeriv ℝ k f y
  have he := A.le_opNorm (fun _ ↦ u)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [unitWellCoeff_pure,unitWellCoeff_pure,←sub_div,abs_div]
  rw [abs_of_nonneg (Nat.cast_nonneg k.factorial : (0:ℝ) ≤ k.factorial)]
  apply (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos k : (1:ℝ) ≤ k.factorial)).trans
  exact he.trans (mul_le_mul_of_nonneg_right H (by positivity))

theorem sampled_weak_quartic_tolerance {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) {e G X : ℝ} (hG : 1+j+|e| ≤ G) (ht : 0 < t)
    (hM : 0 ≤ M) (x u : Fin 2 → ℝ) (hx : ‖x‖ ≤ X) (hu : ‖u‖ ≤ 1) (hsep : r/(a*j)*G*X ≤ t/2) :
    |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 4| ≤
      A*j^4*|unitWellCoeff (realChartValue (S.signedProfile hr hj A e)) x u 0 4|+
      ((24/t)^5*M*G^5*X)*(r/(a*j)) := by
  let s := r/(a*j)
  let y := s • signedFifthDirection j e x
  let v := signedFifthDirection j e u
  let f := realChartValue S.b
  let K := (24/t)^5*M
  have hs : 0 < s := div_pos hr (mul_pos ha hj)
  have hG₀ : 0 ≤ G := by linarith [abs_nonneg e]
  have hX : 0 ≤ X := (norm_nonneg _).trans hx
  have hyv : ‖y‖ ≤ s*G*X := by
    change ‖s • signedFifthDirection j e x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((signedFifthDirection_bound hj.le x).trans
      (mul_le_mul hG hx (norm_nonneg _) hG₀)) hs.le
  have hv : ‖v‖ ≤ G := (signedFifthDirection_bound hj.le u).trans ((mul_le_mul hG hu (norm_nonneg _) hG₀).trans_eq (mul_one _))
  have hf (z : Fin 2 → ℝ) (hz : z ∈ closedBall 0 (t/2)) :
      AnalyticAt ℝ f z ∧ ‖iteratedFDeriv ℝ 5 f z‖ ≤ K := by
    have H := (norm_realSlice_le z).trans (mem_closedBall_zero_iff.mp hz)
    have hmem : realSlice z ∈ ball 0 t := mem_ball_zero_iff.mpr (by linarith only [ht,H])
    refine ⟨analytic_realChartValue (S.analytic_section _ hmem),(realChartValue_norm_jet isOpen_ball S.analytic_section hmem).trans ?_⟩
    have hh := chart_iteratedFDeriv_bound (by positivity : 0 < t/12) S.analytic_section S.section_bound 5
      (z := realSlice z) (mem_ball_zero_iff.mpr (by norm_num; linarith only [ht,H]))
    apply hh.trans_eq
    dsimp only [K]
    field_simp <;> ring
  have hc := pure_well_lipschitz 4 (convex_closedBall (0 : Fin 2 → ℝ) (t/2)) (fun z hz ↦ (hf z hz).1)
    (fun z hz ↦ (hf z hz).2) (mem_closedBall_self (by positivity : 0 ≤ t/2))
    (mem_closedBall_zero_iff.mpr (hyv.trans hsep)) v
  rw [zero_sub,norm_neg] at hc
  have he := signed_pure_order S hr hj hA e x u 4
  have he' : unitWellCoeff f y v 0 4=A*j^4*unitWellCoeff (realChartValue (S.signedProfile hr hj A e)) x u 0 4 := by
    rw [he]
    change _=A*j^4*(a^4/(A*r^4)*s^4*unitWellCoeff f y v 0 4)
    dsimp only [s]
    field_simp <;> ring
  have hab := (abs_abs_sub_abs_le_abs_sub _ _).trans hc
  have H := (abs_le.mp hab).2
  rw [he',abs_mul,abs_of_pos (mul_pos hA (pow_pos hj 4))] at H
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H' : K*‖y‖*‖v‖^4 ≤ K*(s*G*X)*G^4 := by gcongr
  change |unitWellCoeff f 0 v 0 4| ≤ _ + (K*G^5*X)*s
  linarith only [H,H']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
