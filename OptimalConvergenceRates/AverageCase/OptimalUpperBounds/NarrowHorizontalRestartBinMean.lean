import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalRestartHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalFifthBinMean

/-! The improved sampled height and the physical fifth derivative give two factors
of the signed amplitude in the expectation for each sufficiently narrow bin. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem narrow_floor_restarted_height_budget {r a l A j L : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hla : l ≤ a) (hA : 0 < A) (hj : 0 < j) (hL : 1 ≤ L)
    (hfloor : 1/(16*L) < r/(a*j)/(Real.sqrt A*j^2)) (hamp : A^26 ≤ r/l) :
    A^14*j^34*(Real.sqrt A*j^2)^2 ≤ (r/l)^13*(16*L)^13 := by
  let σ := r/l
  let s := Real.sqrt A
  have hs : s^2 = A := Real.sq_sqrt hA.le
  have hσ : 0 < σ := div_pos hr hl
  have hL' := zero_lt_one.trans_le hL
  rw [show r/(a*j)/(Real.sqrt A*j^2) = (r/a)/(Real.sqrt A*j^3) by ring] at hfloor
  have hh := (div_lt_div_iff₀ (by positivity : 0 < 16*L) (by positivity : 0 < Real.sqrt A*j^3)).mp hfloor
  have hrad : s*j^3 ≤ (16*L)*σ := (by linarith only [hh] : Real.sqrt A*j^3 ≤ (16*L)*(r/a)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le hl hla) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  calc (A^14*j^34*(s*j^2)^2)^3 = A^26*(s*j^3)^38 := by rw [← hs]; ring
       _ ≤ σ*((16*L)*σ)^38 := mul_le_mul hamp
          (pow_le_pow_left₀ (by dsimp only [s]; positivity) hrad _) (by positivity) hσ.le
       _ = (16*L)^38*σ^39 := by ring
       _ ≤ (16*L)^39*σ^39 := mul_le_mul_of_nonneg_right
         (pow_le_pow_right₀ (by linarith : 1 ≤ 16*L) (by decide : 38 ≤ 39)) (pow_nonneg hσ.le _)
       _ = (σ^13*(16*L)^13)^3 := by ring

/-- A measurable majorant for the failure height of the actual rotated sampled
bin. At the width floor its budget holds for every `A^26 ≤ r/l`. -/
theorem narrow_horizontal_restarted_bin_mean (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G A₀ C₀ Z : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G)
    (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V) (Z' : ℝ) (hZ' : 0 ≤ Z')
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ L₀ V₀ j₀ D : ℝ, 1 ≤ L₀ ∧ 0 < j₀ ∧ 0 ≤ D ∧
    ∀ {l r L P₀ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → L₀ ≤ L →
      0 ≤ P₀ → ∀ (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(D*P₀*(1+|Real.log r|)))) ∧
        ∀ {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
          {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
          let x := rotatedFlagParameters h i θ
          θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → x = (frameParameters x.1 U).1 → ‖frameParameters x.1 U‖ ≤ Z' →
          P.r=r → l ≤ a → a ≤ 2*l →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) x.1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          ∀ S : SampledPlanarResidual F x.1 U P a δ ha hδ c B R t H J M Q V,
          let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          A ≤ A₀ → 1+j+|e| ≤ G → r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → 1 ≤ q 0 → ‖q‖ ≤ 24 →
          j ≤ j₀ → A^14*j^34*(Real.sqrt A*j^2)^2 ≤ (r/l)^13*P₀ →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
            259+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y →
            ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ) := by
  obtain ⟨L₁,V₁,j₁,D,hL₁,hj₁,hD,Hmean⟩ :=
    narrow_horizontal_bin_fifth_mean h d hd (c := c) (B := B) hδ hR ht hH hJ hM hQ hG hA₀ hC₀ hV Z' hZ' hframes
  obtain ⟨C,V₂,j₂,L₂,hC,hj₂,hL₂,Hcap⟩ := narrow_horizontal_restarted_height (B := B) (H := H) hM ht hQ hG hA₀ hδ
  refine ⟨max L₁ L₂,max V₁ V₂,min j₁ j₂,D*C,hL₁.trans (le_max_left ..),lt_min hj₁ hj₂,
    mul_nonneg hD hC.le,?_⟩
  intro l r L P₀ hl hl₁ hr hr₁ hrl hL hP₀ i m n z A j e
  let σ := r/l
  let w := Real.sqrt A*j^2
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hσ : 0 < σ := div_pos hr hl
  obtain ⟨g,hg,hvol,hentry⟩ := Hmean hl hl₁ hr hr₁ ((le_max_left ..).trans hL)
    (mul_nonneg hC.le hP₀) (mul_nonneg (mul_nonneg hC.le hσ.le) hw) i m n z
  refine ⟨g,hg,?_,?_⟩
  · simpa only [mul_assoc] using hvol
  intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hA he hρ hlead hq hj hpay R' V' y N hR' hV' hN hy hf
  have hcap := Hcap S hr m n z hPr (hrl.trans hla) (hal.trans hl₁) hA he ((le_max_right ..).trans hL)
    hρ (hj.trans (min_le_right ..)) hlead hq hR' ((le_max_right ..).trans hV') hN
  have hyb : y ≤ (C*σ*w)*r^4 := by
    refine (lt_of_not_ge (fun hh ↦ hf (hcap.mono hh))).le.trans ?_
    have hcomp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le hl hla)
      (by positivity : 0 ≤ C*r^4*w)
    calc C*r^4*(r/a)*w = (C*r^4*w)*(r/a) := by ring
         _ ≤ _ := hcomp
         _ = _ := by dsimp only [σ]; ring
  have hb : A^14*j^34*w*(C*σ*w) ≤ σ^14*(C*P₀) := by
    calc _ = (A^14*j^34*w^2)*(C*σ) := by ring
         _ ≤ (σ^13*P₀)*(C*σ) := mul_le_mul_of_nonneg_right hpay (mul_nonneg hC.le hσ.le)
         _ = _ := by ring
  exact hentry hθ hF hx hU hPr hla hal hbox S hA he hρ hlead hq (hj.trans (min_le_left ..)) hb
    hR' ((le_max_left ..).trans hV') (by omega) hy hyb hf

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
