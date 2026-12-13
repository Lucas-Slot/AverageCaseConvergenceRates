import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalGridAlternative
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds

/-! A failed rotated dyadic bin at narrow width has a bounded restarted
profile at a fixed horizontal mesh point. All hypotheses are stated in terms
of the measured quartic and the parameters used in the shell mean. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem narrow_horizontal_bin_restart {M t Q G A₀ δ B H N : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hA₀ : 0 < A₀) (hδ : 0 < δ) (hN : 0 ≤ N) :
    ∃ L₀ V₀ X D j₀ : ℝ, 1 ≤ L₀ ∧ 0 < X ∧ 0 < D ∧ 0 < j₀ ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r L : ℝ} (hr : 0 < r) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      let ρ := r/(a*j)/(Real.sqrt A*j^2)
      let f := realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity) ((2:ℝ)^(m-2)) e)
      let q := (movingRealRows f 0).2.2
      P.r=r → a ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → L₀ ≤ L → ρ ≤ 1/L → j ≤ j₀ →
      1 ≤ q 0 → ‖q‖ ≤ 24 → ∀ {R' V' y : ℝ} {m' : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r →
      V₀ ≤ V' → 4+2*(1+h)^2+((3+h)-2) ≤ m' → 0 ≤ y → ¬chartCertificate P.f R' y V' m' →
      ∀ {ℓ : ℝ}, j ≤ ℓ → ℓ ≤ 1 → ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧
        ∀ x : Fin 2 → ℝ, ‖x‖ ≤ N →
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile f (Pi.single 0 g) ℓ) x‖ ≤ D) ∧
          ‖iteratedFDeriv ℝ 5 (microProfile f (Pi.single 0 g) ℓ) x‖ ≤ D*(ℓ*ρ) := by
  obtain ⟨B₀,C,X,K,ε,j₀,hB₀,hC,hX,hK,hε,hj₀,Hgrid⟩ :=
    signed_horizontal_grid_alternative hM ht hQ hG (Real.sqrt_pos.mpr hA₀)
      (by norm_num : (0:ℝ) ≤ 120) hN zero_lt_one
  let L₀ := max 1 (2*C/ε)
  let D := max K (K*(2*C))
  refine ⟨L₀,max (2*B) ((δ^2/2)*max B₀ (2*H^2)),X,D,min j₀ 1,le_max_left ..,hX,
    hK.trans_le (le_max_left ..),lt_min hj₀ zero_lt_one,?_⟩
  intro h d a c R J V ha p U F P S r L hr m n z A j e ρ f q hPr ha₁ hA₁ he hL hcut hj' hlead hq
    R' V' y m' hR' hV' hm hy hfail
  let A' := (2:ℝ)^(m-2)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hpow : A'=A/4 := by rw [show A'=(2:ℝ)^m/(2:ℝ)^2 from zpow_sub₀ (by norm_num) _ _]; norm_num [A]
  have hsqrt : Real.sqrt A'=Real.sqrt A/2 := by rw [hpow,Real.sqrt_div hA.le]; norm_num
  have hs : Real.sqrt A'*j^2 ≤ Real.sqrt A₀ := (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (pow_le_one₀ hj.le (hj'.trans (min_le_right ..)))).trans (Real.sqrt_le_sqrt (by rw [hpow]; linarith))
  have hL' := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ L₀).trans hL)
  have hLε := (div_le_iff₀ hε).mp ((le_max_right .. : 2*C/ε ≤ L₀).trans hL)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hratio : C*(r/a)/(Real.sqrt A'*j^3)=2*C*ρ := by rw [hsqrt]; dsimp only [ρ]; ring
  have hsmall : C*(r/a)/(Real.sqrt A'*j^3) ≤ ε := by
    rw [hratio]
    refine (mul_le_mul_of_nonneg_left hcut (by positivity)).trans ?_
    rw [one_div,← div_eq_mul_inv]
    exact (div_le_iff₀ hL').mpr (by linarith)
  obtain ⟨v,hv,hfirst,hfour⟩ := S.signed_bin_fourth_bounds hr hj hA' e hM ht hlead hq
  rcases Hgrid S hr hj hA' e hPr ha₁ (hj'.trans (min_le_left ..)) he hs hsmall v hv hfour
    (hfirst.symm ▸ hlead) with hcap | hgrid
  · obtain ⟨w,k,hw,hw',hk,hf⟩ := hcap
    exact (hfail ⟨w,k,hw,hw'.trans hy,hk.trans hm,hf.mono hR' hV'⟩).elim
  · intro ℓ hℓ hℓ₁
    obtain ⟨g,hg,hx,H⟩ := hgrid hℓ hℓ₁
    refine ⟨g,hg,hx,fun x hx' ↦ ?_⟩
    obtain ⟨H₄,H₅⟩ := H x hx'
    refine ⟨fun k hk ↦ (H₄ k hk).trans (le_max_left ..),H₅.trans ?_⟩
    rw [hratio,show K*(ℓ*(2*C*ρ))=K*(2*C)*(ℓ*ρ) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (hj.le.trans hℓ) hρ.le)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
