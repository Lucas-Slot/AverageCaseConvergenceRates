import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealPhysicalFailure
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealBinSummation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds

/-! The physical mean of a narrow signed bin near a real-root model. One
measurable function dominates the failed height at every admissible sample.
The horizontal grid has been summed and one mesh power remains for the shear. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 2600000 in
theorem narrow_real_root_grid_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (hlead : 1 ≤ q₀ 0) (he₀ : e₀ 0^2+e₀ 1^2=1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1)=0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {δ c B R t H J M Q V G α₀ Z C₀ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hG : 1 ≤ G) (hα₀ : 0 < α₀) (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) :
    ∃ (X Rq K : ℝ) (u n₀ : ℕ), 0 < X ∧ 0 < Rq ∧ 0 < K ∧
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
            1 ≤ q 0 → ‖q‖ ≤ 24 →
            (∀ {ℓ : ℝ}, 0 < ℓ → ∀ x y : Fin 2 → ℝ, ‖x+ℓ • y‖ ≤ X →
              ‖(movingRealRows (microProfile f x ℓ) y).2.2-q₀‖ < Rq) →
            ∀ {R' V' target : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → budget ≤ V' →
              (2+(2*(8*(n+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ target →
              ¬chartCertificate P.f R' target V' N → ENNReal.ofReal target ≤ g (F,i) := by
  classical
  have hG₀ := zero_lt_one.trans_le hG
  let Z₀ := α₀*G^2
  have hZ₀ : 0 < Z₀ := by dsimp only [Z₀]; positivity
  obtain ⟨Xg,D,C,hXg,hD,hC,Hrestart⟩ := sampled_horizontal_log_restart
    (B := B) (H := H) hM ht hQ hG hZ₀ (by norm_num : (0:ℝ) < 120) zero_lt_one (sq_pos_of_pos hα₀) hδ
  obtain ⟨two,κ,γ,Xv,T,E,b,K,Bc,Rq,ε,B₀,C₁,K₁,η,Dobs,u,hκ,hγ,hXv,hT,hE,hb,hK,hBc,hRq,hε,
    hB₀,hC₁,hK₁,hη,hDobs,Hroot⟩ := sampled_restarted_real_root_mean (c := c) h d hd hlead he₀ hz hn hfour
    hδ hR ht hH hJ hM hV hG hZ hC₀ hD hC hXg
  let X := Xg+Xv+1
  have hX : 0 < X := by dsimp only [X]; positivity
  let k := C/(α₀*G^2)
  have hk : 0 < k := by dsimp only [k]; positivity
  let tN (n : ℕ) := Bc*(n+2:ℝ)^u
  let Y (n : ℕ) := 2*transverseWeightCost (2*8^6*E) (κ/4) (2*(8+Xv)) (tN n)
  have htn (n : ℕ) : 0 ≤ tN n := by dsimp only [tN]; positivity
  have hyn (n : ℕ) : 0 ≤ Y n := by dsimp only [Y,transverseWeightCost]; positivity
  have htc : CutoffPolynomialBound id tN := (CutoffPolynomialBound.const _ Bc).mul ((CutoffPolynomialBound.degree id).pow u)
  have hyc : CutoffPolynomialBound id Y := (CutoffPolynomialBound.const _ 2).mul
    (transverse_weight_cost_polynomial _ _ _ htc)
  obtain ⟨logAmp,hlog₀,hlog,Hamp⟩ := restarted_real_factor_amplitude h hb.le hK.le hk htn hyn htc hyc
  let m n := 8*(n+5)+1
  have hm : CutoffPolynomialBound id (fun n ↦ (m n : ℝ)) := by
    refine ⟨41,1,by norm_num,?_⟩
    intro n
    rw [abs_of_nonneg (Nat.cast_nonneg _),pow_one]
    dsimp only [m,id]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨Kg,vg,hKg,Hg⟩ := Hrestart m logAmp hlog₀ hm hlog
  let gridB (n : ℕ) := Kg*(n+2:ℝ)^vg
  have hgc : CutoffPolynomialBound id gridB := (CutoffPolynomialBound.const _ Kg).mul ((CutoffPolynomialBound.degree id).pow vg)
  have hgn (n : ℕ) : 0 < gridB n := by dsimp only [gridB]; positivity
  obtain ⟨eq,heq,Hgeo⟩ := real_well_bin_resolution hR ht hG hJ hX.le hZ₀ hη zero_lt_one
  obtain ⟨ew,d₀,hew,hd₀,hd₀₁,Hguard⟩ := restarted_real_window_guard (κ := κ) (γ := γ) (Xv := Xv) (T := T)
    (B₀ := B₀) (K₁ := K₁) hG hC₀ hX.le (zero_le_one.trans hD) (zero_le_one.trans hE) hC hBc.le hC₁ ht hM u
  obtain ⟨U₀,v,hU₀,HU⟩ := restarted_real_bin_budget (h := h) (by omega : 4 ≤ 2*d) two
    (κ := κ) (γ := γ) (C₀ := C₀) (X := X) (Xv := Xv) (D := D) (T := T) (K := Bc) (B₀ := B₀)
    (C₁ := C₁) (K₁ := K₁) (t := t) (M := M) (Dobs := Dobs) (δ := δ) hG₀ (zero_le_one.trans hE) hC hα₀ hd₀ u
  let cut := min eq (min ew (min (ε/C) (min (1/C) ((1/(2*(X+1)*D))/C))))
  have hcut : 0 < cut := by dsimp only [cut]; positivity [zero_lt_one.trans_le hD]
  obtain ⟨Kc,vc,n₀,hKc,Hc⟩ := restarted_real_bin_cutoffs hgc htc hyc hgn (C := C) hcut u
  let binCost (n : ℕ) := 2*δ^2*α₀^2*(gridB n)^4*tN n+4*(2*Xg+G)*(U₀*(n+2:ℝ)^v)*α₀^17*(gridB n)^33
  have hbin : CutoffPolynomialBound id binCost := by
    dsimp only [binCost]
    repeat' first | exact htc | exact hgc | exact CutoffPolynomialBound.degree id | apply CutoffPolynomialBound.const |
      apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow
  have hcost := (((CutoffPolynomialBound.const id Kc).mul ((CutoffPolynomialBound.degree id).pow vc)).max hbin)
  obtain ⟨Kout,vout,hout,Hout⟩ := hcost
  refine ⟨X,Rq,Kout,vout,n₀,hX,hRq,hout,?_⟩
  intro l r j α hl hl₁ hr hr₁ hrl hj hα hα₁ e he n budget hn₀ hjb hβ Θ _ ν _ Fset hFset p hp hframe
  let cutB := Kc*(n+2:ℝ)^vc
  have hboth : max cutB (binCost n) ≤ budget := (le_abs_self _).trans (Hout n)
  have hout₁ := (le_max_left ..).trans hboth
  obtain ⟨hc₁,hgb,hguardc,hshallow,hdeep⟩ := Hc n hn₀
  have hcpos := zero_lt_one.trans_le hc₁
  have hinv := one_div_le_one_div_of_le hcpos hout₁
  have hbudget := (hgb.trans hout₁ : gridB n ≤ budget)
  have hsmall := (hβ.trans hinv).trans hguardc
  have hnp : 1 ≤ (n+2:ℝ)^u := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hcut₀ : r/(l*α*j^3) ≤ cut := hsmall.trans (div_le_self hcut.le hnp)
  have hcq := hcut₀.trans (min_le_left .. : cut ≤ eq)
  have hcw := (min_le_left .. : min ew _ ≤ ew).trans' (min_le_right .. : cut ≤ _)
  have hce := (min_le_right .. : cut ≤ _).trans (min_le_right .. : min ew _ ≤ _)
  have hcp := hce.trans (min_le_right ..)
  have hcell := (le_div_iff₀ hC).mp (hcut₀.trans (hce.trans (min_le_left ..)))
  have hcunit := (le_div_iff₀ hC).mp (hcut₀.trans (hcp.trans (min_le_left ..)))
  have hcrad := (le_div_iff₀ hC).mp (hcut₀.trans (hcp.trans (min_le_right ..)))
  have hl' : l ≤ 1 := by linarith only [hl,hl₁]
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hαj : α*j^2 ≤ Z₀ := mul_le_mul hα₁ (pow_le_pow_left₀ hj.le hjG 2) (sq_nonneg _) hα₀.le
  obtain ⟨hσobs,hscale,Hgeom⟩ := Hgeo hr hl hα hj e he hαj hcq
  obtain ⟨len,hlen,hlenb,Hgrid⟩ := Hg n
  let ℓ := len*j
  have hlen₀ := zero_lt_one.trans_le hlen
  have hℓ : 0 < ℓ := mul_pos hlen₀ hj
  have hjℓ : j ≤ ℓ := le_mul_of_one_le_left hj.le hlen
  have hℓ₁ : ℓ ≤ 1 := (mul_le_mul (hlenb.trans hbudget) hjb hj.le (hgn n |>.le.trans hbudget)).trans_eq
    (by field_simp [ne_of_gt ((hgn n).trans_le hbudget)])
  have hθ : d₀*r ≤ 1 := (mul_le_of_le_one_left hr.le hd₀₁).trans (hr₁.trans (by norm_num))
  let W := restartedRealWindow κ γ G C₀ X Xv D E T C (tN n) B₀ C₁ K₁ t M ℓ
  have hguard : W.guardAtScale ℓ r l α j (d₀*r) := by
    apply Hguard n hr hl hl' hα hj hjG hℓ
    rw [mul_div_assoc]
    exact (mul_le_of_le_one_left (by positivity) hℓ₁).trans
      (hsmall.trans (div_le_div_of_nonneg_right hcw (by positivity)))
  have hτl : C*ℓ*r/(l*α*j^3) ≤ 1 := calc
    _ = ℓ*(r/(l*α*j^3)*C) := by ring
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) hℓ₁).trans hcunit
  let sh := (r^(6+4*h)*l^h/l^3)*r^32
  let per := sh*(U₀*(n+2:ℝ)^v)*(1+|log r|)^2*α^17*j^11*(ℓ/j)^33
  let tail := 4*(δ^2/2*(α₀^2*r^4*ℓ^4))*(tN n*(3/4)^(n+3))
  have hper : 0 ≤ per := by dsimp only [per,sh]; positivity
  have htail : 0 ≤ tail := by dsimp only [tail]; positivity [htn n]
  let center (x : ℝ) : Fin 2 → ℝ := Pi.single 0 (max (-Xg) (min Xg x))
  have hcenter (x : ℝ) : ‖center x‖ ≤ Xg := by
    simp only [center,Pi.norm_single,Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
  have points (x : ℝ) := Hroot hl hl₁ hr hr₁ hj hα hℓ hℓ₁ (mul_pos hd₀ hr) hθ e he hσobs hscale
    ν hFset p hp hframe n (center x) (hcenter x) hguard
  choose gx hgm hgv Hmeasure using points
  let μ := (law ((3+h)+1) (2*d)).prod ν
  let Sset := (univ : Set (Form ((3+h)+1) (2*d))) ×ˢ Fset
  have hν : μ Sset = ν Fset := by rw [Measure.prod_prod,measure_univ,one_mul]
  have hvol (x : ℝ) (_ : x ∈ horizontalShellGrid Xg j) : (∫⁻ v, gx x v ∂μ) ≤ μ Sset*ENNReal.ofReal per := by
    rw [hν]
    exact (hgv x).trans (mul_le_mul_of_nonneg_left (HU n hr hl hl' hα hα₁ hj hjG hjℓ hℓ₁ hθ hτl) bot_le)
  obtain ⟨g,hg,hvol',Hsum⟩ := restarted_real_grid_sum (tail := tail) μ (MeasurableSet.univ.prod hFset)
    hXg hj hjG hper gx hgm hvol
  refine ⟨g,hg,?_,?_⟩
  · rw [← hν]
    apply hvol'.trans
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [← ENNReal.ofReal_add htail (by positivity : 0 ≤ 4*j*(2*Xg+G)*per)]
    apply ENNReal.ofReal_le_ofReal
    have Hpay := restarted_real_mesh_budget h hr (hr₁.trans (by norm_num)) hrl hl' hj (hjℓ.trans hℓ₁)
      hα.le hα₁ hlen₀.le hlenb (htn n) (show 0 ≤ U₀*(n+2:ℝ)^v by positivity) (δ := δ) hXg hG₀.le
    apply Hpay.trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hboth) (sq_nonneg _)) (by positivity)) hj.le
  intro i hi U hpi hU F P a ha S hPr hla hal hF hbox f q hq hnorm hnear R' V' target N hR' hV' hN htarg hfail
  have ha₁ := hal.trans hl₁
  have hgrid' := one_div_le_one_div_of_le (hgn n) hbudget
  have hratio : (r/a)/(sqrt (α^2)*j^3) ≤ r/(l*α*j^3) := by
    rw [sqrt_sq hα.le]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hr.le hl hla) (by positivity)).trans_eq (by ring)
  obtain ⟨series,hs,hax,hfour'⟩ := S.signed_bin_fourth_bounds hr hj (sq_pos_of_pos hα) e hM ht hq hnorm
  have haA : α^2 ≤ α₀^2 := pow_le_pow_left₀ hα.le hα₁ 2
  have hZ' : sqrt (α^2)*j^2 ≤ Z₀ := by simpa only [sqrt_sq hα.le] using hαj
  rcases Hgrid S hr hj (sq_pos_of_pos hα) e hPr (hrl.trans hla) ha₁ haA (hjb.trans hgrid') he hZ'
    (hratio.trans (hβ.trans hgrid')) series hs hfour' (hax ▸ hq) with hzero |
    ⟨x,hx,hxg,P₀,hP,hxP,hrad,htailP,hjets,hfive,Hlift⟩
  · obtain ⟨v,k',hv,hv',hk',hf⟩ := hzero
    exact (hfail ⟨v,k',hv,hv'.trans htarg,hk'.trans hN,hf.mono hR' (hbudget.trans hV')⟩).elim
  have hcent : center x = Pi.single 0 x := by
    simp only [center,min_eq_right (abs_le.mp hxg).2,max_eq_right (abs_le.mp hxg).1]
  let τ := C*(r/a)/(sqrt (α^2)*j^3)
  let s := ℓ*τ
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have htau : τ ≤ r/(l*α*j^3)*C :=
    (show τ = ((r/a)/(sqrt (α^2)*j^3))*C by dsimp only [τ]; ring).le.trans
      (mul_le_mul_of_nonneg_right hratio hC.le)
  have hsle : s ≤ τ := mul_le_of_le_one_left hτ.le hℓ₁
  have hPL := P₀.half_radius_of_small_ratio hD hτ.le hX.le hrad (htau.trans hcrad)
  obtain ⟨hσ,hσt,hsep,hρ,hρX,_⟩ := Hgeom hla
  have Hx := Hmeasure x i hi U hpi hU S hPr hla hal hF hσ hσt hsep hρ hρX
    (hsle.trans (htau.trans hcell)) hbox
  dsimp only at Hx
  rw [hcent] at Hx
  have hnear' (y : Fin 2 → ℝ) (hy : ‖y‖ ≤ Xv) := hnear hℓ (Pi.single 0 x) y (by
    apply (norm_add_le ..).trans
    rw [Pi.norm_single,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg hℓ.le]
    have hxy := (mul_le_mul_of_nonneg_left hy hℓ.le).trans (mul_le_of_le_one_left hXv.le hℓ₁)
    dsimp only [X]; linarith only [hxg,hxy])
  have hroot := Hx P₀ hP hPL hrad htailP hjets hfive hnear'
  have hden := mul_le_mul ((mul_le_of_le_one_left hα.le ha₁).trans hα₁) (pow_le_pow_left₀ hj.le hjG 2)
    (sq_nonneg _) hα₀.le
  have hkr : k*r ≤ s := calc
    _ = C*r/(α₀*G^2) := by dsimp only [k]; ring
    _ ≤ C*r/(a*α*j^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = j*τ := by dsimp only [τ]; rw [sqrt_sq hα.le]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hjℓ hτ.le
  have hAmp := Hamp hr hkr
  have hsmax : s ≤ C/cutB := hsle.trans (htau.trans ((mul_le_mul_of_nonneg_right (hβ.trans hinv) hC.le).trans_eq (by ring)))
  have hys := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hℓ.le hτ.le) hsmax 2) (hyn n)).trans hshallow
  let amp := δ^2/2*(α^2*r^4*ℓ^4)
  have Hfail := restarted_real_physical_failure (m := m n) (amp := amp) (target := target) hj
    (by dsimp only [amp]; positivity) hR' (hbudget.trans hV') hN hdeep hys
    ((le_max_left ..).trans hAmp) ((le_max_right ..).trans hAmp) (Nat.le_refl _) (by dsimp only [m]; omega)
    (fun hv hz hk hE hf ↦ (Hlift hv hz hk hE hf).mono (le_of_eq (by dsimp only [amp,ℓ]; ring))) hroot hfail
  have htbound : 4*amp*(tN n*(3/4)^(n+3)) ≤ tail := by
    dsimp only [tail,amp]
    gcongr
  exact (Hfail.trans (add_le_add (ENNReal.ofReal_le_ofReal htbound) le_rfl)).trans (Hsum (F,i) ⟨mem_univ _,hi⟩ x hx)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
