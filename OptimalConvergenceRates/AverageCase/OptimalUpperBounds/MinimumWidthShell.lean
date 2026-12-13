import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalGrowthBinMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalRestartShell

/-! All minimum-width bins of the sampled quartic are included in the shell
mean. The remaining estimate concerns above-floor real and elliptic bins. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem shell_mean_after_minimum_width_bins (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z Z' C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 < Z' ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      (∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
        let p := rotatedFlagParameters h i θ
        p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') ∧
      ∃ C G A₀ ε D j₀ D₁ : ℝ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < A₀ ∧ 0 < ε ∧ 0 ≤ D ∧ 0 < j₀ ∧ 0 ≤ D₁ ∧
      ∀ W : (Fin 5 → ℝ) → Set (Fin 5 → ℝ),
        (∀ p ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue p x y) →
          ¬IsFourthPowerQuartic p → IsPositiveQuadraticSquare p → ∃ Rq > 0, ball p Rq ⊆ W p) →
      ∃ (I : Finset quarticNonfloorSet) (K₁ : ℝ) (u : ℕ), 1 ≤ K₁ ∧
        (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
          IsPositiveQuadraticSquare p.val) ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
        r/l ≤ ε → τ⁻¹ ≤ S →
      let k := quarticShellTruncation h r
      ∀ b : ℕ, K₁*(k+2:ℝ)^u ≤ L → 800*L^2*(r/l) ≤ min 1 (j₀^6/256) → R' ≤ pathRadiusFraction c (3+h)*r →
        K₁*(k+2:ℝ)^u*9^(k+4) ≤ V' → 327+8*(k+5)+1+2*(1+h)^2+((3+h)-2) ≤ N →
      ∀ {X : ℝ}, 0 ≤ X →
      ∀ g : Fin 5 → ℤ → ℤ → ℤ → Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞,
        (∀ i m n z, Measurable (g i m n z)) →
        (∀ i, ∀ m ∈ quarticScaleIndices C (r/l), ∀ n ∈ quarticScaleIndices C (r/l),
          ∀ z ∈ quarticGridIndices (G/(2:ℝ)^n), (∫⁻ x, g i m n z x ∂(law ((3+h)+1) (2*d)).prod volume) ≤
            ENNReal.ofReal ((2:ℝ)^n*((r^(6+4*h)*l^h/l^3)*r^32*X))) →
      (∀ (i : Fin 5) {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
        {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
        let p := rotatedFlagParameters h i θ
        θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → p = (frameParameters p.1 U).1 → ‖frameParameters p.1 U‖ ≤ Z' →
        P.r = r → l ≤ a → a ≤ 2*l →
        (∀ s : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p.1 U F
          (derivativeSlotEmbedding (by omega) s)| ≤ C₀*jetWidth r a (slotKind s)) →
        ∀ T : SampledPlanarResidual F p.1 U P a δ ha hδ c B R t H J M Q V, ∀ (m n z : ℤ),
          let A := (2 : ℝ)^m
          let j := (2 : ℝ)^n
          let e := j*z
          let ρ := r/(a*j)/(Real.sqrt A*j^2)
          let raw := (movingRealRows (realChartValue T.b) 0).2.2
          let q := (movingRealRows (realChartValue (T.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2 : ℝ)^(m-2)) e)) 0).2.2
          (r/l)/800 ≤ A → A ≤ A₀ → 1+j+|e| ≤ G →
          SignedQuarticBin ((4 : ℝ) • raw) (signedWidthFloor L (r/l)) m n z →
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/(16*L) → ((k+2:ℝ)^b < 1/j ∨ ∃ p ∈ I, q ∈ W p.val) →
          (j₀ < j ∨ (r/l)^12*((Real.sqrt A₀)^17*(16*L)^12) < A^14*j^34*(Real.sqrt A*j^2)) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i m n z (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1 : ℕ):ℝ)/v)*
          (1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
            (X+D₁*(16*L)^13*(1+|Real.log r|)+K₁*((k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2)))*r^32) := by
  classical
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,j₁,D₁,hC,hG,hA₀,hε,hD,_,hD₁,Hshell⟩ :=
    shell_mean_after_restarted_height h d hd hK hc hB hY
  obtain ⟨L₀,V₀,j₀,D₂,hL₀,hj₀,hD₂,Hbin⟩ :=
    narrow_horizontal_growth_bin_mean h d hd (c := c) (B := B) hδ hR ht hH hJ hM.le hQ.le hG hA₀ hC₀ hV Z' hZ'.le hframes
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,hframes,
    C,G,A₀,min ε 1,D,j₀,D₁+D₂*(Real.sqrt A₀)^17,hC,hG,hA₀,lt_min hε zero_lt_one,hD,hj₀,by positivity,?_⟩
  intro W hW
  obtain ⟨I,Kw,u,hKw,hI,Hbase⟩ := Hshell W hW
  let K₁ := max Kw (max L₀ V₀)
  have hK₁ := hKw.trans (le_max_left Kw (max L₀ V₀))
  refine ⟨I,K₁,u,hK₁,hI,?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hεr hS k b hL hwidth hR' hV' hN X hX g hg hgvol hlocal μ
  have hk : 1 ≤ (k+2 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hcoef : K₁ ≤ K₁*(k+2 : ℝ)^u := le_mul_of_one_le_right (zero_le_one.trans hK₁) (one_le_pow₀ hk)
  have hcoef' : Kw*(k+2 : ℝ)^u ≤ K₁*(k+2 : ℝ)^u := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have hnorm : K₁*(k+2 : ℝ)^u ≤ K₁*(k+2 : ℝ)^u*9^(k+4) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hl' : L₀ ≤ L := ((le_max_left L₀ V₀).trans (le_max_right ..)).trans (hcoef.trans hL)
  have hv' : V₀ ≤ V' := ((le_max_right L₀ V₀).trans (le_max_right ..)).trans (hcoef.trans (hnorm.trans hV'))
  have hrl := (div_le_one hl).mp (hεr.trans (min_le_right ..))
  let p := (Real.sqrt A₀)^17*(16*L)^12
  have hL₁ := hL₀.trans hl'
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  let cost := D₂*p*(1+|Real.log r|)
  have hcost : 0 ≤ cost := by dsimp only [cost]; positivity
  choose f hf hfvol hentry using fun (i : Fin 5) (m n z : ℤ) ↦ Hbin hl hl₁ hr hr₁ hrl hl' hp i m n z
  let total i m n z v := g i m n z v + f i m n z v
  have H := Hbase (N := N) hl hl₁ hr hr₁ (hεr.trans (min_le_left ..)) hS b (hcoef'.trans hL) (hwidth.trans (min_le_left ..)) hR'
    ((mul_le_mul_of_nonneg_right hcoef' (by positivity)).trans hV') (by omega)
    (X := X+cost) (add_nonneg hX hcost) total (fun i m n z ↦ (hg i m n z).add (hf i m n z))
  apply (H ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro i m hm n hn z hz
    let j := (2 : ℝ)^n
    let B₀ := (r^(6+4*h)*l^h/l^3)*r^32
    have hj : 0 < j := by dsimp only [j]; positivity
    have hb₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    change (∫⁻ v, g i m n z v + f i m n z v ∂μ.prod volume) ≤ _
    rw [lintegral_add_left (hg i m n z)]
    apply (add_le_add (hgvol i m hm n hn z hz) (hfvol i m n z)).trans_eq
    change ENNReal.ofReal (j*(B₀*X))+ENNReal.ofReal (j*(B₀*cost)) = _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro i F θ U P a ha x hθ hF hx hU hPr hla hal hbox T m n z A j e ρ raw q hlow hhi he hbin
      hlead hqhi hq hρ hcase _ y hy hfail
    have hA : 0 < A := by dsimp only [A]; positivity
    have hj : 0 < j := by dsimp only [j]; positivity
    have hfloor (hh : 1/(16*L) < ρ) : j ≤ j₀ ∧ A^14*j^34*(Real.sqrt A*j^2) ≤ (r/l)^12*p :=
      ⟨narrow_floor_width_le hr hl hla hA hj hj₀.le hL₁ hlow (hwidth.trans (min_le_right ..)) hh,
        narrow_floor_growth_budget hr hl hla hA hhi hj hL₁ hh⟩
    by_cases hp : j ≤ j₀ ∧ A^14*j^34*(Real.sqrt A*j^2) ≤ (r/l)^12*p
    · exact (hentry i m n z hθ hF hx hU hPr hla hal hbox T hhi he hρ hlead hq hp.1 hp.2
        hR' hv' (by omega) hy.1.le hfail).trans (le_add_of_nonneg_left bot_le)
    · have hnof : ¬1/(16*L) < ρ := fun hh ↦ hp (hfloor hh)
      have hout : j₀ < j ∨ (r/l)^12*p < A^14*j^34*(Real.sqrt A*j^2) := by
        by_cases hj' : j ≤ j₀
        · exact Or.inr (lt_of_not_ge (fun hh ↦ hp ⟨hj',hh⟩))
        · exact Or.inl (lt_of_not_ge hj')
      exact (hlocal i hθ hF hx hU hPr hla hal hbox T m n z hlow hhi he hbin hlead hqhi hq
        (le_of_not_gt hnof) (hcase.resolve_left hnof) hout y hy hfail).trans (le_add_of_nonneg_right bot_le)
  · let logR := 1+|Real.log r|
    have hc₁ : 0 ≤ logR := by dsimp only [logR]; positivity
    have hpow : (16*L)^12 ≤ (16*L)^13 := pow_le_pow_right₀ (by linarith : 1 ≤ 16*L) (by decide : 12 ≤ 13)
    have hsum : X+cost+D₁*(16*L)^13*logR ≤ X+(D₁+D₂*(Real.sqrt A₀)^17)*(16*L)^13*logR := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ D₂*(Real.sqrt A₀)^17 by positivity)) hc₁
      change X+D₂*((Real.sqrt A₀)^17*(16*L)^12)*logR+D₁*(16*L)^13*logR ≤ _
      linarith only [hh]
    have hCG : 0 ≤ C+2*G := by linarith only [hC,hG]
    have hKw₁ : Kw ≤ K₁ := le_max_left ..
    change (D+5*((((3+h)+1 : ℕ) : ℝ)/v)*(1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
      (X+cost+D₁*(16*L)^13*logR+Kw*((k+2:ℝ)^(u+21*b)*logR^2)))*r^32 ≤ _
    gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
