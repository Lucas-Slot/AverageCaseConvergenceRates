import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowRealRootGridMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedQuarticCharts

/-! A neighborhood of the original signed quartic row suffices for the
physical mean bound of a narrow real-root bin, uniformly over fine centers. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1300000 in
theorem narrow_real_root_bin_failure_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (hlead : 1 ≤ q₀ 0) (he₀ : e₀ 0^2+e₀ 1^2=1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1)=0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {δ c B R t H J M Q V G α₀ Z C₀ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hG : 1 ≤ G) (hα₀ : 0 < α₀) (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) :
    ∃ (Rq K : ℝ) (u n₀ : ℕ), 0 < Rq ∧ 0 < K ∧
    ∀ {l r j α : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → (hj : 0 < j) →
      0 < α → α ≤ α₀ → ∀ e : ℝ, 1+j+|e| ≤ G →
      let n := quarticShellTruncation h r
      let budget := K*(n+2 : ℝ)^u
      n₀ ≤ n → j ≤ 1/budget → r/(l*α*j^3) ≤ 1/budget →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {Fset : Set Θ},
        MeasurableSet Fset → ∀ p : Θ → AffineParameters (3+h), Measurable p →
        (∀ i ∈ Fset, ∃ U : ChartFrame (3+h), p i = (frameParameters (p i).1 U).1 ∧ ‖frameParameters (p i).1 U‖ ≤ Z) →
        ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
          (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν Fset*ENNReal.ofReal
            (j*((r^(6+4*h)*l^h/l^3)*r^32*(budget*(1+|log r|)^2))) ∧
          ∀ i ∈ Fset, ∀ U : ChartFrame (3+h), p i = (frameParameters (p i).1 U).1 → ‖frameParameters (p i).1 U‖ ≤ Z →
          ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
            (S : SampledPlanarResidual F (p i).1 U P a δ ha hδ c B R t H J M Q V),
            P.r = r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
            (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p i).1 U F
              (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
            let f := realChartValue (S.signedProfile hr hj (α^2) e)
            let q := (movingRealRows f 0).2.2
            1 ≤ q 0 → ‖q‖ ≤ 24 → ‖q-q₀‖ < Rq →
            ∀ {R' V' target : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → budget ≤ V' →
              (2+(2*(8*(n+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ target →
              ¬chartCertificate P.f R' target V' N → ENNReal.ofReal target ≤ g (F,i) := by
  obtain ⟨X,Rq,K,u,n₀,hX,hRq,hK,Hmean⟩ := narrow_real_root_grid_mean (c := c) (B := B) h d hd hlead
    he₀ hz hn hfour hδ hR ht hH hJ hM hQ hV hG hα₀ hZ hC₀
  let Z₀ := α₀*G^2
  have hZ₀ : 0 < Z₀ := by dsimp only [Z₀]; positivity [zero_lt_one.trans_le hG]
  obtain ⟨Bφ,C,ε,D,hBφ,hC,hε,_,hD,Hparent⟩ := sampled_well_parent hM ht hQ hG hZ₀
    (by norm_num : (0:ℝ) ≤ 120) hX.le
  let tol := min (ε/C) ((Rq/2)/(D*C*(X+1)))
  have htpos : 0 < tol := lt_min (div_pos hε hC) (by positivity [zero_lt_one.trans_le hD])
  let Vφ := max (2*B) ((δ^2/2)*max (M*Bφ) (2*H^2))
  let K' := max K (max (1/tol) Vφ)
  have hK' : 0 < K' := hK.trans_le (le_max_left ..)
  refine ⟨Rq/2,K',u,n₀,half_pos hRq,hK',?_⟩
  intro l r j α hl hl₁ hr hr₁ hrl hj hα hα₁ e he n budget hn₀ hjb hβ Θ _ ν _ Fset hFset p hp hframe
  have hp₁ : 1 ≤ (n+2:ℝ)^u := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hKbud : K' ≤ budget := le_mul_of_one_le_right hK'.le hp₁
  have hbud : K*(n+2:ℝ)^u ≤ budget := mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hp₁)
  have hinv := one_div_le_one_div_of_le (mul_pos hK (zero_lt_one.trans_le hp₁)) hbud
  have ht' : 1/budget ≤ tol := by
    have hh : 1/tol ≤ budget := (le_max_left ..).trans ((le_max_right ..).trans hKbud)
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr htpos) hh
  obtain ⟨g,hg,hvol,Hg⟩ := Hmean hl hl₁ hr hr₁ hrl hj hα hα₁ e he hn₀ (hjb.trans hinv)
    (hβ.trans hinv) ν hFset p hp hframe
  refine ⟨g,hg,?_,?_⟩
  · apply hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le)
    gcongr
  intro i hi U hpi hU F P a ha S hPr hla hal hF hbox f q hq hnorm hnear R' V' target N hR' hV' hN htarg hfail
  let β := (r/a)/(sqrt (α^2)*j^3)
  have hratio : β ≤ tol := by
    apply le_trans _ (hβ.trans ht')
    dsimp only [β]
    rw [sqrt_sq hα.le]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hr.le hl hla) (by positivity)).trans_eq (by ring)
  have hτ : C*(r/a)/(sqrt (α^2)*j^3) ≤ ε := by
    rw [mul_div_assoc,mul_comm C]
    exact (le_div_iff₀ hC).mp (hratio.trans (min_le_left ..))
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hαj : sqrt (α^2)*j^2 ≤ Z₀ := by
    rw [sqrt_sq hα.le]
    exact mul_le_mul hα₁ (pow_le_pow_left₀ hj.le hjG 2) (sq_nonneg _) hα₀.le
  obtain ⟨v,hv,_,hfour'⟩ := S.signed_bin_fourth_bounds hr hj (sq_pos_of_pos hα) e hM ht hq hnorm
  rcases Hparent S hr hj (sq_pos_of_pos hα) e hPr he hαj hτ v hv hfour' with
    ⟨T,hT,hTX,_,_,_,hjet⟩ | ⟨k,hk,hcap⟩
  · apply Hg i hi U hpi hU S hPr hla hal hF hbox hq hnorm _ hR' (hbud.trans hV') hN htarg hfail
    intro ℓ hℓ x y hxy
    have hmove := T.micro_quartic_drift hT hX.le hTX hℓ (fun z hz' ↦ (hjet z hz').2) x y hxy
    have hlim := (le_div_iff₀ (show 0 < D*C*(X+1) by positivity [zero_lt_one.trans_le hD])).mp
      (hratio.trans (min_le_right ..))
    have hdist : ‖(movingRealRows (microProfile f x ℓ) y).2.2-q‖ ≤ Rq/2 := by
      apply hmove.trans
      rw [mul_div_assoc C]
      change D*(C*β)*‖x+ℓ • y‖ ≤ Rq/2
      calc _ ≤ D*(C*β)*(X+1) := mul_le_mul_of_nonneg_left (by linarith only [hxy])
               (by dsimp only [β]; positivity [zero_le_one.trans hD])
           _ = β*(D*C*(X+1)) := by ring
           _ ≤ _ := hlim
    have hh := dist_triangle (movingRealRows (microProfile f x ℓ) y).2.2 q q₀
    simp only [dist_eq_norm] at hh
    linarith only [hh,hdist,hnear]
  · have hfac := mul_le_mul_of_nonneg_right (signed_parent_factor_bound (δ := δ) ha (hal.trans hl₁))
      ((mul_nonneg hM hBφ.le).trans (le_max_left (M*Bφ) (2*H^2)))
    have hVV : Vφ ≤ V' := (le_max_right ..).trans ((le_max_right ..).trans (hKbud.trans hV'))
    exact (hfail ⟨0,_,le_rfl,htarg,by omega,hcap.mono hR' ((max_le_max_left _ hfac).trans hVV)⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
