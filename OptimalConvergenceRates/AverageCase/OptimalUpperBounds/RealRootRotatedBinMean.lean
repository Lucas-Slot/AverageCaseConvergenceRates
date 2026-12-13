import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealRootBinFailureMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellBinTruncation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedDyadicShellHeight

/-! The contribution of a wide real-root neighborhood to each of the five
rotated samplers in the separated-shell integral. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem rotated_signed_shell_ratio {r l a A j L : ℝ} (hr : 0 < r) (hl : 0 < l) (ha : 0 < a)
    (hj : 0 < j) (hA : 0 < A) (hL : 0 < L) (hal : a ≤ 2*l)
    (hρ : r/(a*j)/(sqrt A*j^2) ≤ 1/L) : r/(l*(sqrt A/2)*j^3) ≤ 4/L := by
  have hh : 2*(a/l) ≤ 4 := by linarith only [(div_le_iff₀ hl).mpr hal]
  calc
    _ = (2*(a/l))*(r/(a*j)/(sqrt A*j^2)) := by field_simp
    _ ≤ 4*(1/L) := mul_le_mul hh hρ (by positivity) (by norm_num)
    _ = _ := by ring

/-- One genuine product-measure majorant for every fixed rotation and integer bin.
In the wide regime the estimate supplies the factor j required to sum all shears.
The width threshold can be chosen after the coefficient neighborhood. -/
theorem real_root_rotated_bin_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (he : e₀ 0^2+e₀ 1^2=1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1)=0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {R t H J M V G Z Z' C₀ c δ Q A₀ B : ℝ} (hR : 0 < R) (ht : 0 < t) (hH : 0 < H)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ' : 0 ≤ Z')
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hB : 0 ≤ B)
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ (Rq K : ℝ) (p : ℕ), 0 < Rq ∧ 1 ≤ K ∧
      ∀ {l r L : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l →
      let N := quarticShellTruncation h r
      K*(N+2:ℝ)^p ≤ L → ∀ (b : ℕ) (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(K*(N+2:ℝ)^(p+21*b)*(1+|log r|)^2))) ∧
        ∀ {F : Form ((3+h)+1) (2*d)} {θ : PhysicalFlagSample h} {U : ChartFrame (3+h)}
          {P : StoppingInput (3+h)} {a : ℝ} {ha : 0 < a},
          let x := rotatedFlagParameters h i θ
          θ ∈ physicalFlagDomain h Z → ‖F‖ ≤ Z' → x = (frameParameters x.1 U).1 → ‖frameParameters x.1 U‖ ≤ Z' →
          P.r = r → l ≤ a → a ≤ 2*l →
          (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) x.1 U F
            (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth r a (slotKind k)) →
          ∀ S : SampledPlanarResidual F x.1 U P a δ ha hδ c B R t H J M Q V,
          let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
              ((2:ℝ)^(m-2)) e)) 0).2.2
          A ≤ A₀ → 1+j+|e| ≤ G → r/(a*j)/(sqrt A*j^2) ≤ 1/L → 1/j ≤ (N+2:ℝ)^b →
          1 ≤ q 0 → ‖q‖ ≤ 24 → ‖q-q₀‖ < Rq →
          ∀ {R' V' y : ℝ} {m' : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → K*(N+2:ℝ)^p*9^(N+4) ≤ V' →
            8*(N+5)+1+2*(1+h)^2+((3+h)-2) ≤ m' → 0 ≤ y →
            ¬chartCertificate P.f R' y V' m' → ENNReal.ofReal y ≤ g (F,θ) := by
  obtain ⟨Rq,E,D,u,v,hRq,hE,hD,hmean⟩ := real_root_bin_failure_mean h d hd he hz hn hfour (c := c) hR ht hH
    hJ hM hV hG hZ' hC₀ hδ hQ (sqrt_pos.mpr hA₀) hB
  let T := physicalFlagDomain h Z
  have hT := physicalFlagDomain_compact h Z
  let Vflag := (volume T).toReal
  let K := max (max 1 (4/E)) (max D (Vflag*(2*D)))
  let p := max u v
  have hK : 1 ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hD' : D ≤ K := (le_max_left ..).trans (le_max_right ..)
  refine ⟨Rq,K,p,hRq,hK,?_⟩
  intro l r L hl hl₁ hr hr₁ hrl N hL b i m n z A j e
  have hp : 1 ≤ (N+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hL' := (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hp))).trans_le hL
  have hA : 0 < A := by dsimp [A]; positivity
  have hj : 0 < j := by dsimp [j]; positivity
  let α := sqrt A/2
  have hα : 0 < α := half_pos (sqrt_pos.mpr hA)
  have hsq : α^2 = (2:ℝ)^(m-2) := by
    change (sqrt A/2)^2 = _
    rw [div_pow,sq_sqrt hA.le,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  have hcut : 4/L ≤ E/(N+2:ℝ)^u := by
    have hh := (mul_le_mul ((le_max_right (1:ℝ) (4/E)).trans (le_max_left ..))
      (pow_le_pow_right₀ hp (le_max_left u v)) (by positivity) (zero_le_one.trans hK)).trans hL
    apply (div_le_div_iff₀ hL' (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hh hE.le
    convert hmul using 1 <;> field_simp <;> ring
  let Good := A ≤ A₀ ∧ 1+j+|e| ≤ G ∧ r/(l*α*j^3) ≤ E/(N+2:ℝ)^u ∧ 1/j ≤ (N+2:ℝ)^b
  have good {a : ℝ} (ha : 0 < a) (hal : a ≤ 2*l) (hle : A ≤ A₀) (he : 1+j+|e| ≤ G)
      (hρ : r/(a*j)/(sqrt A*j^2) ≤ 1/L) (hjlo : 1/j ≤ (N+2:ℝ)^b) : Good :=
    ⟨hle,he,(rotated_signed_shell_ratio hr hl ha hj hA hL' hal hρ).trans hcut,hjlo⟩
  by_cases ok : Good
  · have hα' : α ≤ sqrt A₀ := (by dsimp [α]; linarith only [sqrt_nonneg A] : α ≤ sqrt A).trans (sqrt_le_sqrt ok.1)
    obtain ⟨g,hg,hvol,hall⟩ := hmean N hr hr₁ hl hl₁ hj hα hα' e ok.2.1 ok.2.2.1 volume
      hT.measurableSet (rotatedFlagParameters h i) (measurable_rotatedFlagParameters h i) (hframes i)
    refine ⟨g,hg,?_,?_⟩
    · have hnum := real_well_truncation_cost (h := h) (v := v) hr (hr₁.trans (by norm_num)) hrl
        (by linarith only [hl,hl₁]) hj hD.le ok.2.2.2
      apply hvol.trans
      apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hnum) bot_le).trans
      rw [← ENNReal.ofReal_toReal hT.measure_ne_top,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      let F := (r^(6+4*h)*l^h/l^3)*r^32
      change Vflag*(j*(F*(2*D*(N+2:ℝ)^(v+21*b)*(1+|log r|)^2))) ≤ _
      calc
        _ = j*(F*((Vflag*(2*D))*(N+2:ℝ)^(v+21*b)*(1+|log r|)^2)) := by ring
        _ ≤ _ := by
          have hvol' : Vflag*(2*D) ≤ K := (le_max_right ..).trans (le_max_right ..)
          have hvp : v+21*b ≤ p+21*b := Nat.add_le_add_right (le_max_right ..) _
          have hF : 0 ≤ F := by dsimp [F]; positivity
          change _ ≤ j*(F*(K*(N+2:ℝ)^(p+21*b)*(1+|log r|)^2))
          gcongr
    · intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hhi he hρ hjlo hlead hnorm hnear R' V' y m'
        hR' hV' hm hy hfail
      have hh := hall θ hθ U hx hU S hPr hla hal hF hbox
      rw [hsq] at hh
      have hcap := mul_le_mul hD' (pow_le_pow_right₀ hp (le_max_right u v)) (by positivity) (zero_le_one.trans hK)
      exact hh hlead hnorm hnear hR' ((mul_le_mul_of_nonneg_right hcap (by positivity)).trans hV') hm hy hfail
  · refine ⟨0,measurable_zero,by simp,?_⟩
    intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hhi he hρ hjlo
    exact (ok (good ha hal hhi he hρ hjlo)).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
