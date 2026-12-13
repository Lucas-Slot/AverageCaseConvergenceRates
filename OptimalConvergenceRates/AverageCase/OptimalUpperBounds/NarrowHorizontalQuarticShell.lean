import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalBinMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WideRealQuarticShell

/-! The separated shell mean after summing the narrow bins covered by the
fourteen-row probability estimate, in addition to the wide real-root charts. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- At sufficiently narrow widths the remaining mean is needed only above the
amplitude-width budget. In particular a floor bin can remain only if the
twenty-fifth power of its amplitude exceeds the eighth power of the shell ratio. -/
theorem shell_mean_after_narrow_bin_budget (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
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
      ∀ b : ℕ, K₁*(k+2:ℝ)^u ≤ L → 800*L^2*(r/l) ≤ 1 → R' ≤ pathRadiusFraction c (3+h)*r →
        K₁*(k+2:ℝ)^u*9^(k+4) ≤ V' → 8*(k+5)+1+2*(1+h)^2+((3+h)-2) ≤ N →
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
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/L → (1/(16*L) < ρ ∨ (k+2:ℝ)^b < 1/j ∨ ∃ p ∈ I, q ∈ W p.val) →
          (j₀ < j ∨ ((r/l)^14*(16*L)^12 < A^14*j^34 ∧ (1/(16*L) < ρ → (r/l)^8 < A^25))) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i m n z (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1 : ℕ):ℝ)/v)*
          (1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
            (X+D₁*(16*L)^12+K₁*((k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2)))*r^32) := by
  classical
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,hC,hG,hA₀,hε,hD,Hwide⟩ :=
    shell_mean_after_wide_real_roots h d hd hK hc hB hY
  obtain ⟨L₀,V₀,j₀,D₁,hL₀,hj₀,hD₁,Hnarrow⟩ :=
    narrow_horizontal_bin_mean h d (by omega) (c := c) (B := B) (V := V)
      hδ hR ht hH hJ hM.le hQ.le hG hA₀ hC₀ hY Z' hframes
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,j₀,D₁,hC,hG,hA₀,hε,hD,hj₀,hD₁,?_⟩
  intro W hW
  obtain ⟨I,Kw,u,hKw,hI,Hshell⟩ := Hwide W hW
  let K₁ := max Kw (max L₀ V₀)
  have hK₁ : 1 ≤ K₁ := hKw.trans (le_max_left ..)
  refine ⟨I,K₁,u,hK₁,hI,?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hεr hS k b hL hwidth hR' hV' hN X hX g hg hb hlocal μ
  have hk : 1 ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hpow : 1 ≤ (k+2:ℝ)^u := one_le_pow₀ hk
  have hcoef : K₁ ≤ K₁*(k+2:ℝ)^u := le_mul_of_one_le_right (zero_le_one.trans hK₁) hpow
  have hcoef' : Kw*(k+2:ℝ)^u ≤ K₁*(k+2:ℝ)^u := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have hnorm : K₁*(k+2:ℝ)^u ≤ K₁*(k+2:ℝ)^u*9^(k+4) :=
    le_mul_of_one_le_right (by positivity : 0 ≤ K₁*(k+2:ℝ)^u) (one_le_pow₀ (by norm_num))
  have hL₁ := ((le_max_left L₀ V₀).trans (le_max_right Kw _)).trans (hcoef.trans hL)
  have hV₁ := ((le_max_right L₀ V₀).trans (le_max_right Kw _)).trans (hcoef.trans (hnorm.trans hV'))
  have hLpos : 1 ≤ L := hL₀.trans hL₁
  let budget := (16*L)^12
  have hbudget : 0 ≤ budget := by dsimp only [budget]; positivity
  choose f hf hb' hentry using fun (i : Fin 5) (m n z : ℤ) ↦
    Hnarrow hl hl₁ hr hr₁ hL₁ hbudget i m n z
  let g' i m n z v := g i m n z v + f i m n z v
  have HH := Hshell hl hl₁ hr hr₁ hεr hS b (hcoef'.trans hL) hwidth hR'
    ((mul_le_mul_of_nonneg_right hcoef' (by positivity)).trans hV') hN
    (X := X+D₁*budget) (add_nonneg hX (mul_nonneg hD₁ hbudget)) g'
    (fun i m n z ↦ (hg i m n z).add (hf i m n z))
  apply (HH ?_ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro i m hm n hn z hz
    let j := (2:ℝ)^n
    let F₀ := (r^(6+4*h)*l^h/l^3)*r^32
    have hj : 0 < j := by dsimp only [j]; positivity
    have hF₀ : 0 ≤ F₀ := by dsimp only [F₀]; positivity
    change (∫⁻ v, g i m n z v + f i m n z v ∂μ.prod volume) ≤ _
    rw [lintegral_add_left (hg i m n z)]
    apply (add_le_add (hb i m hm n hn z hz) (hb' i m n z)).trans_eq
    change ENNReal.ofReal (j*(F₀*X))+ENNReal.ofReal (j*(F₀*(D₁*budget)))=_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro i F θ U P a ha x hθ hF hx hU hPr hla hal hbox T m n z A j e ρ raw q hlow hhi he hbin
      hlead hqhi hq hρ hcase y hy hfail
    by_cases hjn : j ≤ j₀
    · by_cases hpay : A^14*j^34 ≤ (r/l)^14*budget
      · exact (hentry i m n z hθ hF hx hU hPr hla hal hbox T hhi he hρ hlead hq hjn hpay
          hR' hV₁ (by omega) hy.1.le hy.2.le hfail).trans (le_add_of_nonneg_left bot_le)
      · have hamp (hflo : 1/(16*L) < ρ) : (r/l)^8 < A^25 := lt_of_not_ge fun ha' ↦
          hpay (narrow_floor_amplitude_budget hr hl hla (by dsimp only [A]; positivity)
            (by dsimp only [j]; positivity) hLpos hflo ha')
        exact (hlocal i hθ hF hx hU hPr hla hal hbox T m n z hlow hhi he hbin hlead hqhi hq
          hρ hcase (Or.inr ⟨lt_of_not_ge hpay,hamp⟩) y hy hfail).trans (le_add_of_nonneg_right bot_le)
    · exact (hlocal i hθ hF hx hU hPr hla hal hbox T m n z hlow hhi he hbin hlead hqhi hq
        hρ hcase (Or.inl (lt_of_not_ge hjn)) y hy hfail).trans (le_add_of_nonneg_right bot_le)
  · change (D+5*((((3+h)+1 : ℕ):ℝ)/v)*(1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
        (X+D₁*budget+Kw*((k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2)))*r^32 ≤ _
    have hCG : 0 ≤ C+2*G := by linarith only [hC,hG]
    have hKw₁ : Kw ≤ K₁ := le_max_left ..
    gcongr

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
