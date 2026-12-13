import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalRestartTilt
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalGrowthFlagProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalBinProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingVerticalFifthWindow

/-! The two exceptional slopes and the physical fifth derivative are measured
on the same failed dyadic bin. Their two tolerances multiply to the outer
radius ratio. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 850000 in
/-- Probability of the failed dyadic bin, including the affine slope area and mixed fifth constraint. -/
theorem narrow_horizontal_growth_bin_probability (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G A₀ C₀ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G)
    (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (Z : ℝ) (hV : 0 ≤ V) (hZ : 0 ≤ Z) :
    ∃ L₀ V₀ j₀ D : ℝ, 1 ≤ L₀ ∧ 0 < j₀ ∧ 0 ≤ D ∧
    ∀ {l r L : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → L₀ ≤ L →
    ∀ m n z : ℤ,
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      A ≤ A₀ → j ≤ j₀ → 1+j+|e| ≤ G →
      ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
      ∀ p : Θ → AffineParameters (3+h), Measurable p →
      (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
      ∃ E : Set (Form ((3+h)+1) (2*d) × Θ), MeasurableSet E ∧
        (law ((3+h)+1) (2*d)).prod ν E ≤ ν T*ENNReal.ofReal (D*r^(20+4*h)*l^(11+h)*A^14*j^35*(r/l)*(1+|Real.log r|)) ∧
        ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
        ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
          (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
          P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → 1 ≤ q 0 → ‖q‖ ≤ 24 →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
            327+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N → (F,θ) ∈ E := by
  classical
  let hd' : 4 ≤ 2*d := by omega
  obtain ⟨X,Yd,b,J₀,Cg,V₁,j₁,L₁,hX,hY,hb,hJ₀,hCg,hj₁,hL₁,hJj,Hrestart⟩ :=
    narrow_horizontal_restarted_failed_growth (B := B) (H := H) hM ht hQ hG hA₀ hδ
  obtain ⟨η,K,hη,hK,Hprob⟩ := horizontal_growth_flag_probability h d hd' (c := c) hδ hR ht hH hJ hM
    hX (zero_le_one.trans hY) (zero_le_one.trans hb) Z V
  obtain ⟨ηf,Vf,Df,hηf,hDf,Hfifth⟩ :=
    moving_vertical_fifth_window h d hd (c := c) (B := B) (H := H) hδ hR ht hJ hM hQ hV hG
      hZ hC₀ (Real.sqrt_pos.mpr hA₀)
  let ε := min η ηf
  have hε := lt_min hη hηf
  let L₀ := max L₁ (max (2/ηf) (2*Real.sqrt A₀*G*(X+Yd+5)/ε))

  refine ⟨L₀,max V₁ Vf,min j₁ 1,K*Df*J₀^16*Cg,hL₁.trans (le_max_left ..),lt_min hj₁ zero_lt_one,
    by positivity [zero_lt_one.trans_le hJ₀],?_⟩
  intro l r L hl hl₁ hr hr₁ hrl hL m n z A j e hAc hjc he Θ _ ν _ T hT p hp hframe
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  have hj' : j ≤ 1 := hjc.trans (min_le_right ..)
  let A' := (2:ℝ)^(m-2)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hpow : A'=A/4 := by rw [show A'=(2:ℝ)^m/(2:ℝ)^2 from zpow_sub₀ (by norm_num) _ _]; norm_num [A]
  have hsqrt : Real.sqrt A'=Real.sqrt A/2 := by rw [hpow,Real.sqrt_div hA.le]; norm_num
  let height := Real.sqrt A*j^2
  have hheight : 0 < height := by dsimp only [height]; positivity
  have hL₁' : L₁ ≤ L := (le_max_left ..).trans hL
  have hLpos : 1 ≤ L := hL₁.trans hL₁'
  have hL' := zero_lt_one.trans_le hLpos
  have hratio {a : ℝ} (ha : 0 < a) (hρ : r/(a*j)/height ≤ 1/L) :
      (r/a)/(Real.sqrt A'*j^3) ≤ ηf := by
    calc _ = 2*(r/(a*j)/height) := by rw [hsqrt]; dsimp only [height]; ring
         _ ≤ 2*(1/L) := by gcongr
         _ = 2/L := by ring
         _ ≤ ηf := (div_le_iff₀ hL').mpr (by
           have H := (div_le_iff₀ hηf).mp (((le_max_left ..).trans (le_max_right ..)).trans hL :
             2/ηf ≤ L)
           linarith only [H])
  let Good := r/l ≤ ε ∧ r/(l*j)*(1+j+|e|)*(X+Yd+5) ≤ ε ∧ r ≤ height
  have good {a : ℝ} (ha : 0 < a) (hal : a ≤ 2*l) (hρ : r/(a*j)/height ≤ 1/L) : Good := by
    have hg := horizontal_restart_observation_scale hr hl ha hal hA hAc hj hj' he (add_nonneg hX (zero_le_one.trans hY)) hL'
      hε (((le_max_right ..).trans (le_max_right ..)).trans hL) hρ
    have hs : r/(a*j) ≤ height := (div_le_one hheight).mp (hρ.trans (div_le_one_of_le₀ hLpos hL'.le))
    have haj : a*j ≤ 1 := (mul_le_of_le_one_right ha.le hj').trans (hal.trans hl₁)
    exact ⟨hg.1,hg.2,(le_div_self hr.le (mul_pos ha hj) haj).trans hs⟩
  let κ := Cg*(r/l)/height
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hℓ : 0 < J₀*j := mul_pos (zero_lt_one.trans_le hJ₀) hj
  have hℓ₁ : J₀*j ≤ 1 := (mul_le_mul_of_nonneg_left (hjc.trans (min_le_left ..)) (zero_le_one.trans hJ₀)).trans hJj
  by_cases hok : Good ∧ κ ≤ 1
  · obtain ⟨ok,hκ₁⟩ := hok
    have hs' : Real.sqrt A'*j^2 ≤ height := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg A]) (sq_nonneg _)
    have hheight' : height ≤ Real.sqrt A₀ := (mul_le_of_le_one_right (Real.sqrt_nonneg A)
      (pow_le_one₀ hj.le hj')).trans (Real.sqrt_le_sqrt hAc)
    obtain ⟨Y,hY,hbudget,Hflag⟩ := Hfifth hl hr (hr₁.trans (by norm_num)) hj hA' hheight
      ok.2.2 hs' (hs'.trans hheight') (ok.1.trans (min_le_right ..)) e he p hp
    let W := Df*r^(4+4*h)*l^(11+h)*height*(1+|Real.log r|)
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    obtain ⟨E,hE,hvol,hsource⟩ := Hprob hl hl₁ hr hr₁ hj hj' hA' hℓ hℓ₁ hκ hκ₁ e
      (ok.1.trans (min_le_left ..)) (ok.2.1.trans (min_le_left ..)) ν hT p hp hframe Y hY W hW (fun θ _ ↦ hbudget θ)
    refine ⟨E,hE,?_,?_⟩
    · apply hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le)
      have hA'le : A' ≤ A := by rw [hpow]; exact div_le_self hA.le (by norm_num)
      calc _ ≤ K*W*r^16*A^14*j^19*(J₀*j)^16*κ := by gcongr
           _ = _ := by
             dsimp only [W,κ]
             rw [pow_add r 20,pow_add r 4]
             field_simp [hheight.ne']
             <;> ring
    · intro θ hθ U hf hU F P a ha S hPr hla hal hF hflag q hρ hlead hq R' V' y N hR' hV' hN hy hfail
      have ha₁ := hal.trans hl₁
      obtain ⟨_,g,hg,hgX,hlow,_,hbad⟩ := Hrestart S hr m n z hPr hl hla hal (hrl.trans hla) (hal.trans hl₁) hAc he hL₁' hρ
        (hjc.trans (min_le_left ..)) hlead hq hR' ((le_max_left ..).trans hV') hN hy hfail
      apply hsource θ hθ U hf hU S hPr hla hal ?_ g hg hgX hlow hbad
      exact Hflag θ U hf hU S hPr hla hal ha₁ hF (hratio ha hρ) hflag hlead hq
        hR' ((le_max_right ..).trans hV') (by omega) hy hfail
  · refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
    intro θ hθ U hf hU F P a ha S hPr hla hal hF hflag q hρ hlead hq R' V' y N hR' hV' hN hy hfail
    have hh := Hrestart S hr m n z hPr hl hla hal (hrl.trans hla) (hal.trans hl₁) hAc he hL₁' hρ
        (hjc.trans (min_le_left ..)) hlead hq hR' ((le_max_left ..).trans hV') hN hy hfail
    exact (hok ⟨good ha hal hρ,hh.1⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
