import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowHorizontalBinProbability
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedDyadicShellHeight

/-! The fourteen-row probability pays the full physical height on a range of
narrow amplitude and width bins, including bins at the width floor. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem restart_height_scale (h : ℕ) {r l A j Y D P : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hj : 0 < j) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hp : A^14*j^34 ≤ (r/l)^14*P) :
    (Y*r^4)*(D*r^(20+4*h)*l^(11+h)*A^14*j^35) ≤
      j*((r^(6+4*h)*l^h/l^3)*r^32*(Y*D*P)) := by
  calc _ = (Y*D*r^(24+4*h)*l^(11+h)*j)*(A^14*j^34) := by
             rw [pow_add r 20,pow_add r 24]
             ring
       _ ≤ (Y*D*r^(24+4*h)*l^(11+h)*j)*((r/l)^14*P) :=
             mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by
             rw [pow_add r 24,pow_add r 6,pow_add l 11]
             field_simp
             <;> ring

/-- On the width floor the fourteen-row budget pays every bin with
`A^25 ≤ (r/l)^8`, at a cost polynomial in the cutoff. -/
theorem narrow_floor_amplitude_budget {r a l A j L : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hla : l ≤ a) (hA : 0 < A) (hj : 0 < j) (hL : 1 ≤ L)
    (hfloor : 1/(16*L) < r/(a*j)/(Real.sqrt A*j^2))
    (hamp : A^25 ≤ (r/l)^8) :
    A^14*j^34 ≤ (r/l)^14*(16*L)^12 := by
  let σ := r/l
  have hσ : 0 < σ := div_pos hr hl
  have hα := Real.sqrt_pos.mpr hA
  have ha := hl.trans_le hla
  have hL' := zero_lt_one.trans_le hL
  have he : r/(a*j)/(Real.sqrt A*j^2) = (r/a)/(Real.sqrt A*j^3) := by ring
  rw [he] at hfloor
  have hrad : Real.sqrt A*j^3 ≤ (16*L)*σ := by
    have hh := (div_lt_div_iff₀ (show 0 < 16*L by positivity) (show 0 < Real.sqrt A*j^3 by positivity)).mp hfloor
    have hrl : r/a ≤ σ := div_le_div_of_nonneg_left hr.le hl hla
    exact (by linarith only [hh] : Real.sqrt A*j^3 ≤ (16*L)*(r/a)).trans
      (mul_le_mul_of_nonneg_left hrl (by positivity))
  have hs : (Real.sqrt A)^34=A^17 := by
    rw [show 34=2*17 by decide,pow_mul,Real.sq_sqrt hA.le]
  have h34 : (16*L)^34 ≤ (16*L)^36 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  have hc : (A^14*j^34)^3 ≤ (σ^14*(16*L)^12)^3 := calc
    _ = A^25*(Real.sqrt A*j^3)^34 := by rw [mul_pow (Real.sqrt A),hs]; ring
    _ ≤ σ^8*((16*L)*σ)^34 := mul_le_mul hamp (pow_le_pow_left₀ (by positivity) hrad 34) (by positivity) (by positivity)
    _ = σ^42*(16*L)^34 := by ring
    _ ≤ σ^42*(16*L)^36 := mul_le_mul_of_nonneg_left h34 (by positivity)
    _ = _ := by ring
  exact le_of_not_gt fun hh ↦ (not_le_of_gt (pow_lt_pow_left₀ hh (by positivity) (by decide : 3 ≠ 0))) hc

set_option maxHeartbeats 650000 in
/-- A fixed rotation and dyadic bin carry their share of the shell mean whenever
`A^14*j^34 ≤ (r/l)^14*P`. The cost of the shear sum is included. -/
theorem narrow_horizontal_bin_mean (h d : ℕ) (hd : 4 ≤ 2*d)
    {δ c B R t H J M Q V G A₀ C₀ Y Z : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t)
    (hH : 0 < H) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G)
    (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (hY : 0 ≤ Y) (Z' : ℝ)
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ L₀ V₀ j₀ D : ℝ, 1 ≤ L₀ ∧ 0 < j₀ ∧ 0 ≤ D ∧
    ∀ {l r L P₀ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → L₀ ≤ L →
      0 ≤ P₀ → ∀ (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(D*P₀))) ∧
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
          j ≤ j₀ → A^14*j^34 ≤ (r/l)^14*P₀ →
          ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
            4+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → y ≤ Y*r^4 →
            ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  obtain ⟨L₀,V₀,j₀,D,hL₀,hj₀,hD,Hprob⟩ :=
    narrow_horizontal_bin_probability h d hd (c := c) (B := B) (V := V)
      hδ hR ht hH hJ hM hQ hG hA₀ hC₀ Z'
  let T := physicalFlagDomain h Z
  let v := (volume T).toReal
  let K := v*(Y*D)
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hc := physicalFlagDomain_compact h Z
  refine ⟨L₀,V₀,j₀,K,hL₀,hj₀,by dsimp only [K]; positivity,?_⟩
  intro l r L P₀ hl hl₁ hr hr₁ hL hP₀ i m n z A j e
  have hj : 0 < j := by dsimp only [j]; positivity
  by_cases ok : A ≤ A₀ ∧ 1+j+|e| ≤ G ∧ j ≤ j₀ ∧ A^14*j^34 ≤ (r/l)^14*P₀
  · obtain ⟨E,hE,hvol,hfail⟩ := Hprob hl hl₁ hr hr₁ hL m n z ok.1 ok.2.2.1 ok.2.1 volume
      hc.measurableSet (rotatedFlagParameters h i) (measurable_rotatedFlagParameters h i) (hframes i)
    let g := E.indicator (fun _ ↦ ENNReal.ofReal (Y*r^4))
    refine ⟨g,measurable_const.indicator hE,?_,?_⟩
    · rw [show (∫⁻ x, g x ∂(law ((3+h)+1) (2*d)).prod volume) = _
        from lintegral_indicator_const hE (ENNReal.ofReal (Y*r^4))]
      apply (mul_le_mul_of_nonneg_left hvol bot_le).trans
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity)]
      apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (restart_height_scale h hr hl hj hY hD ok.2.2.2)) bot_le).trans_eq
      rw [← ENNReal.ofReal_toReal hc.measure_ne_top,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      congr 1
      dsimp only [K,v,T]
      ring
    · intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q _ _ hρ hlead hq _ _ R' V' y N hR' hV' hN hy hy' hf
      have hin := hfail θ hθ U hx hU S hPr hla hal hF hbox hρ hlead hq hR' hV' hN hy hf
      change ENNReal.ofReal y ≤ E.indicator (fun _ ↦ ENNReal.ofReal (Y*r^4)) (F,θ)
      rw [indicator_of_mem hin]
      exact ENNReal.ofReal_le_ofReal hy'
  · refine ⟨0,measurable_zero,by simp,?_⟩
    intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hA he hρ hlead hq hj' hpay
    exact (ok ⟨hA,he,hj',hpay⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
