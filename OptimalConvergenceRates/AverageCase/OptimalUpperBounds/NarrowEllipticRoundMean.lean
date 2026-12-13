import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRestartedEllipticRound
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticRoundMean

/-! The fixed horizontal restart grid gives the sharp Gaussian mean on
narrow near-round signed charts, uniformly down to the allowed width floor. -/

noncomputable section

open Set Metric MeasureTheory Real Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem narrow_elliptic_round_mean (h d : ℕ) (hd : 2 ≤ d) {δ c B R t H J M Q V G Z C₀ α₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀) :
    ∃ η j₀ ε V₀ C : ℝ, 0 < η ∧ 0 < j₀ ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ {l r j α : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → (hj : 0 < j) → 0 < α →
      α ≤ α₀ → j ≤ j₀ → ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ ε → (r/l)/(α*j^3) ≤ ε →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {Fset : Set Θ}, MeasurableSet Fset →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ Fset, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν Fset *
        ENNReal.ofReal (j*((r^(6+4*h)*l^h/l^3)*r^32)*(C*(1+|log r|)^2)) ∧
      ∀ θ ∈ Fset, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        ‖(movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2-roundQuarticCoefficients‖ ≤ η →
        ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
        (2+(2*(37+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
        ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  have hG₀ := zero_lt_one.trans_le hG
  let A₀ := α₀*G^2
  have hA₀ : 0 < A₀ := mul_pos hα₀ (sq_pos_of_pos hG₀)
  obtain ⟨Xg,J₀,P₀,C,K,T,j₀,ε,η,Vd,hXg,hJ₀,hP,hC,hCK,hT,hj₀,hJj,hε,hη,prepare⟩ :=
    sampled_restarted_elliptic_round (B:=B) (H:=H) hM ht hQ hG hA₀ (sq_pos_of_pos hα₀) hδ
  let X := Xg+(P₀+K)
  have hK := hC.trans hCK
  have hK₀ := zero_lt_one.trans_le hK
  have hX : 0 ≤ X := add_nonneg hXg (add_nonneg (zero_le_one.trans hP) hK₀.le)
  let D := 4*C+1
  have hD : 0 < D := by dsimp only [D]; linarith only [hC]
  obtain ⟨ηg,Vg,Cg,hηg,hCg,mean⟩ := elliptic_shell_radial_center_mean h d hd (c:=c) (B:=B)
    hδ hR ht hH hJ hM hQ hV hG hZ hC₀ hA₀ hX (zero_le_one.trans hP) hD hK hT hC ⟨1/8,by norm_num⟩
  let guard := A₀*G*(X+5)
  have hguard : 0 < guard := by dsimp only [guard]; positivity
  let δ₀ := min (min ηg ε) (min ((min ε (1/K))/T) (min (ηg/guard) (1/G)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hηg hε) (lt_min (div_pos (lt_min hε (by positivity)) hT)
    (lt_min (div_pos hηg hguard) (by positivity)))
  let κ := T/A₀
  have hκ : 0 < κ := div_pos hT hA₀
  let E := 2+2*((1+|log κ|+|log C|)/log 2)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let Zg := 2*Xg+G
  have hZg : 0 ≤ Zg := by dsimp only [Zg]; positivity
  let cost := E*Zg*Cg*α₀^17*G^12*J₀^34
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  refine ⟨min η (1/8),j₀,δ₀,max Vd Vg,cost,lt_min hη (by norm_num),hj₀,hδ₀,hcost,?_⟩
  intro l r j α hl hl₁ hr hr₁ hrl hj hα hα₁ hjj e he hrl' hsmall Θ _ ν _ Fset hset p hp Hframe
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hA : α*j^2 ≤ A₀ := mul_le_mul hα₁ (pow_le_pow_left₀ hj.le hjG _) (sq_nonneg _) hα₀.le
  let ℓ := J₀*j
  have hℓ : 0 < ℓ := mul_pos (zero_lt_one.trans_le hJ₀) hj
  have hℓ₁ : ℓ ≤ 1 := (mul_le_mul_of_nonneg_left hjj (zero_le_one.trans hJ₀)).trans hJj
  let s := (r/l)/(α*j^3)
  let τ := T*ℓ*r/(l*α*j^3)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have htau : τ=ℓ*(T*s) := by dsimp only [τ,s]; ring
  have hscap := (le_div_iff₀ hT).mp (hsmall.trans ((min_le_right ..).trans (min_le_left ..)))
  have hτcap : τ ≤ min ε (1/K) := by
    rw [htau]
    exact (mul_le_of_le_one_left (mul_nonneg hT.le hs.le) hℓ₁).trans (by simpa only [mul_comm T] using hscap)
  have hKτ : K*τ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hK₀).mp (hτcap.trans (min_le_right ..))
  have hτ₁ := (le_mul_of_one_le_left hτ.le hK).trans hKτ
  have hl' : l ≤ 1 := by linarith only [hl₁,hl]
  have htail := hsmall.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨hrs,hsc⟩ := elliptic_outer_sampling_guards hG hA₀ hX hl hl' hr hj hα hA he
    (htail.trans (min_le_right ..)) (htail.trans (min_le_left ..))
  let grid := (horizontalShellGrid Xg j).filter (fun u ↦ |u| ≤ Xg)
  let point := fun u : ℝ ↦ (Pi.single 0 u : Fin 2 → ℝ)
  let I := grid.image point
  have hcard : (I.card:ℝ)*j ≤ Zg := by
    have hc : I.card ≤ (horizontalShellGrid Xg j).card := card_image_le.trans (card_filter_le ..)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj.le).trans
      ((horizontalShellGrid_card hXg hj).trans (add_le_add_right hjG _))
  have hdom (x : Fin 2 → ℝ) (hx : x ∈ I) : ‖x‖+ℓ*(P₀+K) ≤ X := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have hxu : ‖point u‖ ≤ Xg := by
      simpa only [point,Pi.norm_single,Real.norm_eq_abs] using (mem_filter.mp hu).2
    exact add_le_add hxu (mul_le_of_le_one_left (add_nonneg (zero_le_one.trans hP) hK₀.le) hℓ₁)
  obtain ⟨g,hg,hvol,Hg⟩ := mean hl hl₁ hr hr₁ hj hα hℓ hrs hA e he
    (hrl'.trans ((min_le_left ..).trans (min_le_left ..))) hsc I hcard (.normal (D:=D)) hKτ hdom ν hset p hp Hframe
  have hden := (mul_le_of_le_one_left (mul_nonneg hα.le (sq_nonneg j)) hl').trans hA
  have hlow : κ*r ≤ τ := by
    have heq : τ=J₀*T*r/(l*(α*j^2)) := by dsimp only [τ,ℓ]; field_simp
    rw [heq]; apply (le_div_iff₀ (by positivity)).mpr
    calc κ*r*(l*(α*j^2)) = κ*(l*(α*j^2))*r := by ring
         _ ≤ κ*A₀*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden hκ.le) hr.le
         _ = T*r := by dsimp only [κ]; rw [div_mul_cancel₀ _ hA₀.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hT.le hJ₀) hr.le
  have hcount := elliptic_radial_log_budget (B:=C) hτ hτ₁ hr hκ hlow
  let sh := (r^(6+4*h)*l^h/l^3)*r^32
  have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
  have hunit : ℓ/j=J₀ := mul_div_cancel_right₀ _ hj.ne'
  let rest := Zg*Cg*sh*α^17*j^13*J₀^34*(1+|log r|)
  have hrest : 0 ≤ rest := by dsimp only [rest]; positivity
  refine ⟨g,hg,hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le),?_⟩
  · rw [hunit]
    calc _ = (2+2*((|log τ|+log C)/log 2))*rest := by dsimp only [rest,sh,τ]; ring
         _ ≤ E*(1+|log r|)*rest := mul_le_mul_of_nonneg_right hcount hrest
         _ = j*sh*((E*Zg*Cg*α^17*j^12*J₀^34)*(1+|log r|)^2) := by dsimp only [rest]; ring
         _ ≤ _ := by
           change _ ≤ j*sh*((E*Zg*Cg*α₀^17*G^12*J₀^34)*(1+|log r|)^2)
           gcongr
  intro i hi U hU hUz F P a ha S hPr hla hal hF hflag hnear R' V' y N hR' hV' hN hy hfail
  let q := (movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2
  obtain ⟨hq₀,hq⟩ := elliptic_near_round_quartic_bounds (hnear.trans (min_le_right ..))
  have hrat := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hr.le hl hla)
    (by positivity : 0 ≤ α*j^3)
  have hβ : (r/a)/(sqrt (α^2)*j^3) ≤ s := by simpa only [sqrt_sq hα.le] using hrat
  have hscale : ℓ*(T*((r/a)/(sqrt (α^2)*j^3))) ≤ τ := by
    rw [htau]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hT.le) hℓ.le
  obtain ⟨x,hx,hxg,bin,ρ,hρ,hρ₁,hτρ,hbin,hwin⟩ := prepare S hr hj (sq_pos_of_pos hα) e hPr (hrl.trans hla)
    (hal.trans hl₁) (pow_le_pow_left₀ hα.le hα₁ 2) hjj he (by simpa only [sqrt_sq hα.le] using hA)
    (hβ.trans (hsmall.trans ((min_le_left ..).trans (min_le_right ..)))) hscale (hτcap.trans (min_le_left ..))
    (hnear.trans (min_le_left ..)) hR' ((le_max_left ..).trans hV') hN hy hfail
  exact Hg i hi U hU hUz S hPr hla hal hF (hrat.trans (hsmall.trans ((min_le_left ..).trans (min_le_left ..))))
    hflag hq₀ hq hR' ((le_max_right ..).trans hV') (by omega) hy hfail (point x)
    (mem_image_of_mem point (mem_filter.mpr ⟨hx,hxg⟩)) bin ρ hρ hρ₁ hτρ hbin hwin

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
