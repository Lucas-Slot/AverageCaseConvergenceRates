import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticPreparedRound
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticShellRadialMean

/-! A Gaussian majorant for the actual near-round signed quartic at the
original chart scale. Its dependence on the signed width is explicit. -/

noncomputable section

open Set Metric MeasureTheory Real Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_radial_log_budget {τ r κ B : ℝ} (hτ : 0 < τ) (hu : τ ≤ 1) (hr : 0 < r)
    (hκ : 0 < κ) (hl : κ*r ≤ τ) :
    2+2*((|log τ|+log B)/log 2) ≤ (2+2*((1+|log κ|+|log B|)/log 2))*(1+|log r|) := by
  have H := Real.log_le_log (mul_pos hκ hr) hl
  rw [Real.log_mul hκ.ne' hr.ne'] at H
  have h : |log τ| ≤ |log κ|+|log r| := by
    rw [abs_of_nonpos (Real.log_nonpos hτ.le hu)]
    linarith only [H,neg_abs_le (log κ),neg_abs_le (log r)]
  have he : |log τ|+log B ≤ (1+|log κ|+|log B|)*(1+|log r|) := by
    nlinarith only [h,le_abs_self (log B),mul_nonneg (abs_nonneg (log κ)) (abs_nonneg (log r)),
      mul_nonneg (abs_nonneg (log B)) (abs_nonneg (log r))]
  calc _ ≤ 2*(1+|log r|)+2*(((1+|log κ|+|log B|)*(1+|log r|))/log 2) :=
          add_le_add (by linarith only [abs_nonneg (log r)])
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (Real.log_pos (by norm_num)).le) (by norm_num))
       _ = _ := by ring

theorem elliptic_outer_sampling_guards {G A₀ X η r l j α e : ℝ} (hG : 1 ≤ G) (hA₀ : 0 < A₀)
    (hX : 0 ≤ X) (hl : 0 < l) (hl' : l ≤ 1) (hr : 0 < r) (hj : 0 < j) (hα : 0 < α)
    (hA : α*j^2 ≤ A₀) (he : 1+j+|e| ≤ G)
    (hs : (r/l)/(α*j^3) ≤ 1/G) (hc : (r/l)/(α*j^3) ≤ η/(A₀*G*(X+5))) :
    r ≤ α*j^2 ∧ r/(l*j)*(1+j+|e|)*(X+5) ≤ η := by
  let s := (r/l)/(α*j^3)
  have hs₀ : 0 < s := by dsimp only [s]; positivity
  have hG₀ := zero_lt_one.trans_le hG
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hX' : 0 < X+5 := by linarith
  constructor
  · have H : s*(l*j) ≤ 1 := (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hj.le hl').trans hjG) hs₀.le).trans
      ((le_div_iff₀ hG₀).mp hs)
    calc r = (s*(l*j))*(α*j^2) := by dsimp only [s]; field_simp
         _ ≤ _ := mul_le_of_le_one_left (by positivity) H
  · calc _ = s*((α*j^2)*(1+j+|e|)*(X+5)) := by dsimp only [s]; field_simp
         _ ≤ s*(A₀*G*(X+5)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul hA he (by positivity) hA₀.le) hX'.le) hs₀.le
         _ ≤ _ := (le_div_iff₀ (by positivity)).mp hc

/-- At each allowed signed scale the majorant covers every near-round sample
where the physical certificate fails. -/
theorem sampled_elliptic_round_mean (h d : ℕ) (hd : 2 ≤ d) {δ c B R t H J M Q V G Z C₀ A₀ Am : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀) :
    ∃ η ε V₀ C : ℝ, 0 < η ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ {l r j α : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → (hj : 0 < j) → 0 < α →
      α^2 ≤ Am → α*j^2 ≤ A₀ → ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ ε → (r/l)/(α*j^3) ≤ ε →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {Fset : Set Θ}, MeasurableSet Fset →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ Fset, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν Fset *
        ENNReal.ofReal (j*((r^(6+4*h)*l^h/l^3)*r^32)*(C*α^17*(1/j)^21*(1+|log r|)^2)) ∧
      ∀ θ ∈ Fset, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        ‖(movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2-roundQuarticCoefficients‖ ≤ η →
        ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
        37+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  obtain ⟨T,η,ε,P₀,C,K,Vd,hT,hη,hε,hP,hC,hCK,prepare⟩ :=
    sampled_elliptic_prepared_round (A₀:=Am) (B:=B) (H:=H) hM ht hQ hG hA₀ hδ
  let X := P₀+K
  have hK := hC.trans hCK
  have hK₀ := zero_lt_one.trans_le hK
  have hX : 0 ≤ X := add_nonneg (zero_le_one.trans hP) hK₀.le
  let D := 4*C+1
  have hD : 0 < D := by dsimp only [D]; linarith only [hC]
  obtain ⟨ηg,Vg,Cg,hηg,hCg,mean⟩ := elliptic_shell_radial_center_mean h d hd (c:=c) (B:=B)
    hδ hR ht hH hJ hM hQ hV hG hZ hC₀ hA₀ hX (zero_le_one.trans hP) hD hK hT hC ⟨1/8,by norm_num⟩
  let guard := A₀*G*(X+5)
  have hG₀ := zero_lt_one.trans_le hG
  have hX₀ : 0 < X+5 := by linarith
  have hguard : 0 < guard := by dsimp only [guard]; positivity
  let δ₀ := min ηg (min ((min ε (1/K))/T) (min (ηg/guard) (1/G)))
  have hδ₀ : 0 < δ₀ := lt_min hηg (lt_min (div_pos (lt_min hε (by positivity)) hT)
    (lt_min (div_pos hηg hguard) (by positivity)))
  let L := (1+|Am|)*G^3
  have hL : 0 < L := by dsimp only [L]; positivity
  let κ := T/L
  have hκ : 0 < κ := div_pos hT hL
  let E := 2+2*((1+|log κ|+|log C|)/log 2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨min η (1/8),δ₀,max Vd Vg,E*Cg,lt_min hη (by norm_num),hδ₀,mul_nonneg hE hCg,?_⟩
  intro l r j α hl hl₁ hr hr₁ hj hα hAm hA e he hrl hsmall Θ _ ν _ Fset hset p hp Hframe
  let s := (r/l)/(α*j^3)
  let τ := T*1*r/(l*α*j^3)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have htau : τ=T*s := by dsimp only [τ,s]; ring
  have hσ := hsmall.trans (min_le_right ..)
  have hτcap := (le_div_iff₀ hT).mp (hσ.trans (min_le_left ..))
  rw [mul_comm,←htau] at hτcap
  have hKτ : K*τ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hK₀).mp (hτcap.trans (min_le_right ..))
  have hτ₁ := (le_mul_of_one_le_left hτ.le hK).trans hKτ
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hl' : l ≤ 1 := by linarith only [hl₁,hl]
  have htail := hσ.trans (min_le_right ..)
  obtain ⟨hrs,hsc⟩ := elliptic_outer_sampling_guards hG hA₀ hX hl hl' hr hj hα hA he
    (htail.trans (min_le_right ..)) (htail.trans (min_le_left ..))
  let I : Finset (Fin 2 → ℝ) := {0}
  obtain ⟨g,hg,hvol,Hg⟩ := mean hl hl₁ hr hr₁ hj hα zero_lt_one hrs hA e he (hrl.trans (min_le_left ..)) hsc
    I (Zg:=j) (by simp [I]) (.normal (D:=D)) hKτ (by simp [I,X]) ν hset p hp Hframe
  have hα₁ : α ≤ 1+|Am| := by nlinarith only [hAm,le_abs_self Am,sq_nonneg (α-1/2)]
  have hden : l*α*j^3 ≤ L := mul_le_mul ((mul_le_of_le_one_left hα.le hl').trans hα₁)
    (pow_le_pow_left₀ hj.le hjG _) (pow_nonneg hj.le _) (by positivity)
  have hlow : κ*r ≤ τ := by
    apply (le_div_iff₀ (by positivity : 0 < l*α*j^3)).mpr
    calc κ*r*(l*α*j^3) = κ*(l*α*j^3)*r := by ring
         _ ≤ κ*L*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden hκ.le) hr.le
         _ = _ := by dsimp only [κ]; rw [div_mul_cancel₀ _ hL.ne',mul_one]
  have hcount := elliptic_radial_log_budget (B:=C) hτ hτ₁ hr hκ hlow
  let sh := (r^(6+4*h)*l^h/l^3)*r^32
  let rest := Cg*j*sh*α^17*j^13*(1/j)^34*(1+|log r|)
  have hrest : 0 ≤ rest := by dsimp only [rest,sh]; positivity
  refine ⟨g,hg,hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le),?_⟩
  · calc _ = (2+2*((|log τ|+log C)/log 2))*rest := by dsimp only [rest,sh,τ]; ring
         _ ≤ E*(1+|log r|)*rest := mul_le_mul_of_nonneg_right hcount hrest
         _ = _ := by dsimp only [rest,sh]; field_simp
  intro θ hθ U hU hUz F P a ha S hPr hla hal hF hflag hnear R' V' y N hR' hV' hN hy hfail
  let q := (movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2
  have hdist : ‖q-roundQuarticCoefficients‖ ≤ 1/8 := hnear.trans (min_le_right ..)
  obtain ⟨hq₀,hq⟩ := elliptic_near_round_quartic_bounds hdist
  have hrat := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hr.le hl hla)
    (by positivity : 0 ≤ α*j^3)
  have hscale : T*(r/a)/(Real.sqrt (α^2)*j^3) ≤ τ := by
    rw [Real.sqrt_sq hα.le,mul_div_assoc,htau]
    exact mul_le_mul_of_nonneg_left hrat hT.le
  obtain ⟨bin,ρ,hρ,hρ₁,hτρ,hbin,hwin⟩ := prepare S hr hj (sq_pos_of_pos hα) e hPr (hal.trans hl₁)
    (hr₁.trans (by norm_num)) hAm he (by simpa only [Real.sqrt_sq hα.le] using hA)
    hscale (hτcap.trans (min_le_left ..)) (hnear.trans (min_le_left ..)) hR' ((le_max_left ..).trans hV') hN hy hfail
  apply Hg θ hθ U hU hUz S hPr hla hal hF (hrat.trans (hsmall.trans (min_le_left ..))) hflag hq₀ hq
    hR' ((le_max_right ..).trans hV') (by omega) hy hfail 0 (by simp [I]) bin ρ hρ hρ₁ hτρ hbin
  simpa only [τ,one_pow,mul_one] using hwin

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
