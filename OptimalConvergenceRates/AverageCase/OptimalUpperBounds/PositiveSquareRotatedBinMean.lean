import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveSquareBinMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealRootRotatedBinMean

/-! The all-width positive-square estimate on the actual rotated dyadic
bins, including the shear-count factor. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem positive_square_rotated_bin_mean (h d : ℕ) (hd : 2 ≤ d) {q : Fin 5 → ℝ} (hq : 0 < q 0)
    (hsquare : IsPositiveQuadraticSquare q) {δ c B R t H J M Q V G Z Z' C₀ A₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ' : 0 ≤ Z')
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀)
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ Rq K : ℝ, 0 < Rq ∧ 1 ≤ K ∧
    ∀ {l r L : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → K ≤ L →
      ∀ (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(K*(1+|log r|)^2))) ∧
        ∀ {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
          {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
          let x := rotatedFlagParameters h i θ
          θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → x = (frameParameters x.1 U).1 → ‖frameParameters x.1 U‖ ≤ Z' →
          P.r=r → l ≤ a → a ≤ 2*l →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) x.1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          ∀ S : SampledPlanarResidual F x.1 U P a δ ha hδ c B R t H J M Q V,
          let v := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          A ≤ A₀ → 1+j+|e| ≤ G → r/(a*j)/(sqrt A*j^2) ≤ 1/L → ‖v-q‖ < Rq →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → K ≤ V' →
            (2+(2*(37+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y →
            ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ) := by
  obtain ⟨Rq,ε,V₀,C,hRq,hε,hC,mean⟩ := positive_square_bin_mean h d hd hq hsquare (c:=c) (B:=B)
    hδ hR ht hH hJ hM hQ hV hG hZ' hC₀ (sqrt_pos.mpr hA₀)
  let T := physicalFlagDomain h Z
  have hT := physicalFlagDomain_compact h Z
  let Vflag := (volume T).toReal
  let K := max (max 1 (4/ε)) (max V₀ (Vflag*C))
  have hK : 1 ≤ K := (le_max_left ..).trans (le_max_left ..)
  refine ⟨Rq,K,hRq,hK,?_⟩
  intro l r L hl hl₁ hr hr₁ hrl hKL i m n z A j e
  have hL := zero_lt_one.trans_le (hK.trans hKL)
  have cut : 4/L ≤ ε := by
    have H := (div_le_iff₀ hε).mp ((le_max_right (1:ℝ) (4/ε)).trans ((le_max_left ..).trans hKL))
    exact (div_le_iff₀ hL).mpr (by linarith only [H])
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  let α := sqrt A/2
  have hα : 0 < α := half_pos (sqrt_pos.mpr hA)
  have hsq : α^2=(2:ℝ)^(m-2) := by
    dsimp only [α]; rw [div_pow,sq_sqrt hA.le,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]; rfl
  let Good := A ≤ A₀ ∧ 1+j+|e| ≤ G ∧ (r/l)/(α*j^3) ≤ ε
  have existsGood {a : ℝ} (ha : 0 < a) (hal : a ≤ 2*l) (hle : A ≤ A₀) (he : 1+j+|e| ≤ G)
      (hρ : r/(a*j)/(sqrt A*j^2) ≤ 1/L) : Good := by
    refine ⟨hle,he,?_⟩
    calc (r/l)/(α*j^3) = r/(l*α*j^3) := by ring
         _ ≤ 4/L := rotated_signed_shell_ratio hr hl ha hj hA hL hal hρ
         _ ≤ _ := cut
  by_cases ok : Good
  · have hα' : α ≤ sqrt A₀ := (by dsimp only [α]; linarith only [sqrt_nonneg A] : α ≤ sqrt A).trans (sqrt_le_sqrt ok.1)
    obtain ⟨g,hg,hvol,Hg⟩ := mean hl hl₁ hr hr₁ hrl hj hα hα' e ok.2.1 ok.2.2
      volume hT.measurableSet (rotatedFlagParameters h i) (measurable_rotatedFlagParameters h i) (hframes i)
    refine ⟨g,hg,hvol.trans ?_,?_⟩
    · rw [← ENNReal.ofReal_toReal hT.measure_ne_top,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      let sh := (r^(6+4*h)*l^h/l^3)*r^32
      have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
      have hcost : Vflag*C ≤ K := (le_max_right ..).trans (le_max_right ..)
      calc _ = j*(sh*((Vflag*C)*(1+|log r|)^2)) := by dsimp only [Vflag,T,sh]; ring
           _ ≤ _ := by change _ ≤ j*(sh*(K*(1+|log r|)^2)); gcongr
    intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S v hAA he hρ hnear R' V' y N hR' hV' hN hy hfail
    have H := Hg θ hθ U hx hU S hPr hla hal hF hbox
    rw [hsq] at H
    exact H hnear hR' (((le_max_left ..).trans (le_max_right ..)).trans hV') hN hy hfail
  · refine ⟨0,measurable_zero,by simp,?_⟩
    intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S v hAA he hρ
    exact (ok (existsGood ha hal hAA he hρ)).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
