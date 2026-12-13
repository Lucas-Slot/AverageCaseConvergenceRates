import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowEllipticRoundMean

/-! A common measure bound for all signed widths near the round quadratic
square. The horizontal restart constants depend only on the fixed chart. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def EllipticBinMajorant (h d : ℕ) (hd : 2 ≤ d) (q : Fin 5 → ℝ)
    (rad δ c B R t H J M Q V Z C₀ l r j α e V₀ C : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hj : 0 < j) : Prop :=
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
      ‖(movingRealRows (realChartValue (S.signedProfile hr hj (α^2) e)) 0).2.2-q‖ < rad →
      ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
      (2+(2*(37+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
      ENNReal.ofReal y ≤ g (F,θ)

theorem elliptic_round_all_widths (h d : ℕ) (hd : 2 ≤ d) {δ c B R t H J M Q V G Z C₀ α₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hα₀ : 0 < α₀) :
    ∃ η ε V₀ C : ℝ, 0 < η ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ {l r j α : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l → (hj : 0 < j) →
      0 < α → α ≤ α₀ → ∀ e : ℝ, 1+j+|e| ≤ G → (r/l)/(α*j^3) ≤ ε →
      EllipticBinMajorant h d hd roundQuarticCoefficients η δ c B R t H J M Q V Z C₀ l r j α e V₀ C hδ hr hj := by
  have hG₀ := zero_lt_one.trans_le hG
  obtain ⟨ηn,j₀,εn,Vn,Cn,hηn,hj₀,hεn,hCn,narrow⟩ := narrow_elliptic_round_mean h d hd (c:=c) (B:=B)
    hδ hR ht hH hJ hM hQ hV hG hZ hC₀ hα₀
  obtain ⟨ηw,εw,Vw,Cw,hηw,hεw,hCw,wide⟩ := sampled_elliptic_round_mean h d hd (c:=c) (B:=B) (Am:=α₀^2)
    hδ hR ht hH hJ hM hQ hV hG hZ hC₀ (mul_pos hα₀ (sq_pos_of_pos hG₀))
  let C := max Cn (Cw*α₀^17*(1/j₀)^21)
  let ε' := min εn εw
  have hε := lt_min hεn hεw
  refine ⟨min ηn ηw,min ε' (ε'/(α₀*G^3)),max Vn Vw,C,lt_min hηn hηw,
    lt_min hε (div_pos hε (by positivity)),hCn.trans (le_max_left ..),?_⟩
  intro l r j α hl hl₁ hr hr₁ hrl hj hα hα₁ e he hs Θ _ ν _ Fset hset p hp Hframe
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hpos : 0 < (r/l)/(α*j^3) := by positivity
  have hrl' : r/l ≤ ε' := by
    calc r/l = ((r/l)/(α*j^3))*(α*j^3) := (div_mul_cancel₀ _ (by positivity : 0 < α*j^3).ne').symm
         _ ≤ ((r/l)/(α*j^3))*(α₀*G^3) := mul_le_mul_of_nonneg_left (mul_le_mul hα₁
          (pow_le_pow_left₀ hj.le hjG _) (pow_nonneg hj.le _) hα₀.le) hpos.le
         _ ≤ _ := (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right ..))
  by_cases hn : j ≤ j₀
  · obtain ⟨g,hg,hvol,Hg⟩ := narrow hl hl₁ hr hr₁ hrl hj hα hα₁ hn e he (hrl'.trans (min_le_left ..))
      (hs.trans ((min_le_left ..).trans (min_le_left ..))) ν hset p hp Hframe
    refine ⟨g,hg,hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le),?_⟩
    · have hCC : Cn ≤ C := le_max_left ..
      gcongr
    intro i hi U hU hUz F P a ha S hPr hla hal hF hflag hnear R' V' y N hR' hV' hN hy hfail
    exact Hg i hi U hU hUz S hPr hla hal hF hflag (hnear.le.trans (min_le_left ..)) hR'
      ((le_max_left ..).trans hV') hN hy hfail
  · have hαG := mul_le_mul hα₁ (pow_le_pow_left₀ hj.le hjG 2) (sq_nonneg _) hα₀.le
    obtain ⟨g,hg,hvol,Hg⟩ := wide hl hl₁ hr hr₁ hj hα (pow_le_pow_left₀ hα.le hα₁ 2) hαG e he
      (hrl'.trans (min_le_right ..)) (hs.trans ((min_le_left ..).trans (min_le_right ..))) ν hset p hp Hframe
    refine ⟨g,hg,hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le),?_⟩
    · have hjinv := one_div_le_one_div_of_le hj₀ (le_of_not_ge hn)
      have hcap : Cw*α^17*(1/j)^21 ≤ C := (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hα.le hα₁ _) hCw) (pow_le_pow_left₀ (by positivity) hjinv _) (by positivity) (by positivity)).trans (le_max_right ..)
      gcongr
    intro i hi U hU hUz F P a ha S hPr hla hal hF hflag hnear R' V' y N hR' hV' hN hy hfail
    exact Hg i hi U hU hUz S hPr hla hal hF hflag (hnear.le.trans (min_le_right ..)) hR'
      ((le_max_right ..).trans hV') (by omega) hy hfail

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
