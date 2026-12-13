import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticShellCenterMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialScaleList

/-! The physical elliptic shell mean for a sample-dependent radial bin.
Rounding its radius and summing the fixed list costs one logarithm. -/

noncomputable section

open Set Metric MeasureTheory Real Filter Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_shell_radial_center_mean (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G Z C₀ A₀ X P₀ D K T₀ Bρ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀) (hX : 0 ≤ X) (hP₀ : 0 ≤ P₀)
    (hD : 0 < D) (hK : 1 ≤ K) (hT₀ : 0 < T₀) (hBρ : 1 ≤ Bρ)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ {l r j α ℓ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < α → 0 < ℓ → r ≤ α*j^2 → α*j^2 ≤ A₀ →
    ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ (I : Finset (Fin 2 → ℝ)) {Zg : ℝ}, (I.card : ℝ)*j ≤ Zg →
    let τ := T₀*ℓ*r/(l*α*j^3)
    ∀ frame : EllipticCubicFrame D, K*τ ≤ 1 → (∀ x ∈ I, ‖x‖+ℓ*(P₀+K) ≤ X) →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T *
        ENNReal.ofReal ((2+2*((|log τ|+log Bρ)/log 2))*Zg*C*((r^(6+4*h)*l^h/l^3)*r^32)*α^17*j^13*(ℓ/j)^34*(1+|log r|)) ∧
      ∀ θ ∈ T, ∀ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 → ‖frameParameters (p θ).1 U‖ ≤ Z →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a}
        (S : SampledPlanarResidual F (p θ).1 U P a δ ha hδ c B R t H J M Q V),
        P.r=r → l ≤ a → a ≤ 2*l → ‖F‖ ≤ Z → (r/a)/(α*j^3) ≤ η →
        (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) (p θ).1 U F
          (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
        let f := realChartValue (S.signedProfile hr hj (α^2) e)
        let q := (movingRealRows f 0).2.2
        leading.val ≤ q 0 → ‖q‖ ≤ 24 → ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 3+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
        ∀ x ∈ I, ∀ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ → ρ ≤ 1/2 → τ ≤ Bρ*ρ^2 →
        (bin = .small → ρ = Real.sqrt τ) →
        (∀ W : ℝ, ρ ≤ W → W ≤ 2*ρ → bin.preparedCenter frame K τ W P₀ ℓ x f ∧
          y ≤ (2*δ^2*α^2*r^4*ℓ^4*τ)*(K*W^5)) → ENNReal.ofReal y ≤ g (F,θ) := by
  obtain ⟨η,V₀,C,hη,hC,H⟩ := elliptic_shell_prepared_center_mean h d hd (c:=c) (B:=B)
    hδ hR ht hH hJ hM hQ hV hG hZ hC₀ hA₀ hX hP₀ hD (zero_lt_one.trans_le hK) hT₀ leading
  refine ⟨η,V₀,C,hη,hC,?_⟩
  intro l r j α ℓ hl hl₁ hr hr₁ hj hα hℓ hrh hscale e he hσ hsc I Zg hcard τ frame hKτ hdomain
    Θ _ ν _ T hT p hp hframe
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨n,R',kind,hcount,hlist,hcover⟩ := elliptic_radial_scale_list hBρ hK hτ hKτ
  obtain ⟨g,hg,hvol,Hg⟩ := H hl hl₁ hr hr₁ hj hα hℓ hrh hscale e he hσ hsc I hcard n R' kind
    (fun _ ↦ frame) (fun i ↦ ⟨(hlist i).1,(hlist i).2.2⟩) (fun x hx i ↦ (by
      have hR := mul_le_of_le_one_right (zero_le_one.trans hK) (hlist i).2.1
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hR P₀) hℓ.le) ‖x‖).trans (hdomain x hx)))
    ν hT p hp hframe
  have hZg : 0 ≤ Zg := (mul_nonneg (Nat.cast_nonneg I.card) hj.le).trans hcard
  refine ⟨g,hg,hvol.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by gcongr)) bot_le),?_⟩
  intro θ hθ U hpU hZ' F P a ha S hPr hla hal hF hratio hflag f q hlead hq
    r₀ v₀ y N hr₀ hv₀ hN hy hfail x hx bin ρ hρ hρ₁ hτρ hsmall hprep
  obtain ⟨i,hi,hu,hu'⟩ := hcover bin ρ hρ hρ₁ hτρ hsmall
  obtain ⟨hw,hh⟩ := hprep (R' i) hu hu'
  exact Hg θ hθ U hpU hZ' S hPr hla hal hF hratio hflag hlead hq hr₀ hv₀ hN hy hfail x hx i (hi.symm ▸ hw) hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
