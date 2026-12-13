import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedQuarticShellHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticShellIndexCount

/-! Summation of the local amplitudes, widths and shears in the true failure integral.
Each local estimate concerns one deterministic rotation and integer bin. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def binMajorant {Ω : Type*} (C η G : ℝ) (g : ℤ → ℤ → ℤ → Ω → ℝ≥0∞) (x : Ω) : ℝ≥0∞ :=
  ∑ m ∈ quarticScaleIndices C η, ∑ n ∈ quarticScaleIndices C η,
    ∑ z ∈ quarticGridIndices (G/(2:ℝ)^n), g m n z x

private theorem measurable_binMajorant {Ω : Type*} [MeasurableSpace Ω] (C η G : ℝ)
    {g : ℤ → ℤ → ℤ → Ω → ℝ≥0∞} (hg : ∀ m n z, Measurable (g m n z)) :
    Measurable (binMajorant C η G g) :=
  Finset.measurable_fun_sum _ (fun m _ ↦ Finset.measurable_fun_sum _ (fun n _ ↦
    Finset.measurable_fun_sum _ (fun z _ ↦ hg m n z)))

private theorem le_binMajorant {Ω : Type*} {C η G : ℝ} (g : ℤ → ℤ → ℤ → Ω → ℝ≥0∞)
    {m n z : ℤ} (hm : m ∈ quarticScaleIndices C η) (hn : n ∈ quarticScaleIndices C η)
    (hz : z ∈ quarticGridIndices (G/(2:ℝ)^n)) (x : Ω) : g m n z x ≤ binMajorant C η G g x := by
  apply (single_le_sum (f := fun z ↦ g m n z x) (fun _ _ ↦ bot_le) hz).trans
  apply (single_le_sum (f := fun n ↦ ∑ z ∈ quarticGridIndices (G/(2:ℝ)^n), g m n z x)
    (fun _ _ ↦ bot_le) hn).trans
  exact single_le_sum (f := fun m ↦ ∑ n ∈ quarticScaleIndices C η,
    ∑ z ∈ quarticGridIndices (G/(2:ℝ)^n), g m n z x) (fun _ _ ↦ bot_le) hm

private theorem lintegral_sum_budget {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset α) (g : α → Ω → ℝ≥0∞) (b : α → ℝ) (hg : ∀ i ∈ I, Measurable (g i))
    (hb : ∀ i ∈ I, 0 ≤ b i) (hmean : ∀ i ∈ I, (∫⁻ x, g i x ∂μ) ≤ ENNReal.ofReal (b i)) :
    (∫⁻ x, ∑ i ∈ I, g i x ∂μ) ≤ ENNReal.ofReal (∑ i ∈ I, b i) := by
  rw [lintegral_finsetSum _ hg,ENNReal.ofReal_sum_of_nonneg hb]
  exact sum_le_sum hmean

private theorem lintegral_binMajorant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {C η G X : ℝ} (hC : 1 ≤ C) (hG : 0 ≤ G) (hX : 0 ≤ X) (g : ℤ → ℤ → ℤ → Ω → ℝ≥0∞)
    (hg : ∀ m n z, Measurable (g m n z))
    (hb : ∀ m ∈ quarticScaleIndices C η, ∀ n ∈ quarticScaleIndices C η,
      ∀ z ∈ quarticGridIndices (G/(2:ℝ)^n), (∫⁻ x, g m n z x ∂μ) ≤ ENNReal.ofReal ((2:ℝ)^n*X)) :
    (∫⁻ x, binMajorant C η G g x ∂μ) ≤ ENNReal.ofReal
      ((1+2*((|Real.log η|+Real.log C)/Real.log 2))^2*((C+2*G)*X)) := by
  let I := quarticScaleIndices C η
  let J (n : ℤ) := quarticGridIndices (G/(2:ℝ)^n)
  have hpos (n : ℤ) : 0 ≤ (2:ℝ)^n*X := by positivity
  apply le_trans _ (ENNReal.ofReal_le_ofReal (quartic_shell_index_sum hC hG hX
    (fun _ n _ ↦ (2:ℝ)^n*X) (fun _ _ _ _ _ _ ↦ le_rfl)))
  apply lintegral_sum_budget μ I _ _ (fun m _ ↦ Finset.measurable_fun_sum _ (fun n _ ↦
    Finset.measurable_fun_sum _ (fun z _ ↦ hg m n z)))
    (fun _ _ ↦ sum_nonneg (fun n _ ↦ sum_nonneg (fun _ _ ↦ hpos n)))
  intro m hm
  apply lintegral_sum_budget μ I _ _ (fun n _ ↦ Finset.measurable_fun_sum _ (fun z _ ↦ hg m n z))
    (fun n _ ↦ sum_nonneg (fun _ _ ↦ hpos n))
  intro n hn
  exact lintegral_sum_budget μ (J n) _ _ (fun z _ ↦ hg m n z) (fun _ _ ↦ hpos n) (hb m hm n hn)

/-- A shell bound from individual measurable bin estimates, including the cost of the five
orientations, of all integer shears, and of the amplitude and width indices. -/
theorem quartic_bin_shell_mean (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z Z' C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 < Z' ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      (∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
        let p := rotatedFlagParameters h i θ
        p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') ∧
      ∃ C G A₀ ε D : ℝ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < A₀ ∧ 0 < ε ∧ 0 ≤ D ∧
      ∀ W : (Fin 5 → ℝ) → Set (Fin 5 → ℝ),
        (∀ p ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue p x y) →
          ¬IsFourthPowerQuartic p → RealRootOrPositiveSquare p → ∃ Rq > 0, ball p Rq ⊆ W p) →
      ∃ (I : Finset quarticNonfloorSet) (L₀ V₀ : ℝ), 1 ≤ L₀ ∧
        (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
          RealRootOrPositiveSquare p.val) ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
        r/l ≤ ε → τ⁻¹ ≤ S → L₀ ≤ L → 800*L^2*(r/l) ≤ 1 → R' ≤ pathRadiusFraction c (3+h)*r →
        V₀ ≤ V' → 6+2*(1+h)^2+((3+h)-2) ≤ N →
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
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/L → (1/(16*L) < ρ ∨ ∃ p ∈ I, q ∈ W p.val) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i m n z (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1 : ℕ):ℝ)/v)*
          (1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*X)*r^32) := by
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,G,A₀,ε,D,hG,hA₀,hε,hD,hshell⟩ := failed_quartic_shell_height h d hd hK hc hB hY
  obtain ⟨C,hC,hrange⟩ := quartic_shell_index_ranges hA₀ hG
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,hC,hG,hA₀,hε,hD,?_⟩
  intro W hW
  obtain ⟨I,L₀,V₀,hL₀,hI,hcenters⟩ := hshell W hW
  refine ⟨I,max 1 L₀,V₀,le_max_left ..,hI,?_⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hε' hS hL' hwidth hR' hV' hN X hX g hg hb hlarge μ
  have hL : 1 ≤ L := (le_max_left ..).trans hL'
  let Wflag := r^(6+4*h)*l^h/l^3
  let Tcount := 1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2)
  let b := Tcount^2*((C+2*G)*(Wflag*r^32*X))
  let total i := binMajorant C (r/l) G (g i)
  have hmean := hcenters hl hl₁ hr hr₁ hε' hS ((le_max_right ..).trans hL') hwidth hR' hV' hN
    total (fun i ↦ measurable_binMajorant _ _ _ (hg i))
  have htotal (i : Fin 5) : (∫⁻ x, total i x ∂μ.prod volume) ≤ ENNReal.ofReal b :=
    lintegral_binMajorant _ hC (zero_le_one.trans hG) (by dsimp [Wflag]; positivity) _ (hg i) (hb i)
  apply (hmean ?_).trans
  · have hsum : (∑ i, ∫⁻ x, total i x ∂μ.prod volume) ≤ 5*ENNReal.ofReal b := by
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ ↦ htotal i)
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq
    have hG' := zero_lt_one.trans_le hG
    have hC' := zero_lt_one.trans_le hC
    change ENNReal.ofReal (D*r^32) + ((((3+h)+1 : ℕ):ℝ≥0∞)*(ENNReal.ofReal (v*Wflag))⁻¹)*
      (5*ENNReal.ofReal b) = _
    have hflag : 0 < Wflag := by dsimp [Wflag]; positivity
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_inv_of_pos (mul_pos hv hflag),
      show (5:ℝ≥0∞) = ENNReal.ofReal (5:ℝ) by norm_num]
    have hb' : 0 ≤ b := by dsimp [b]; positivity
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [b,Tcount]
    field_simp <;> ring
  · intro i F θ U P a ha p hθ hF hp hU hPr hla hal hbox T m n z A j e ρ raw q
      hlo hhi he hbin hfirst hsecond hnorm hρ hcase y hy hfail
    have hρ' : ρ ≤ 1 := hρ.trans ((one_div_le_one_div_of_le zero_lt_one hL).trans_eq (by norm_num))
    obtain ⟨hm,hn,hz⟩ := hrange hl hr ha hal m n z hlo hhi he hρ'
    exact (hlarge i hθ hF hp hU hPr hla hal hbox T m n z hlo hhi he hbin hfirst hsecond hnorm
      hρ hcase y hy hfail).trans (le_binMajorant _ hm hn hz _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
