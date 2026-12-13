import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticShellBinMajorants
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealRootRotatedBinMean

/-! The wide real-root neighborhoods in the separated planar shell have the
required mean bound. The remaining integrals concern the width floor, narrow
horizontal charts, and neighborhoods of positive quadratic squares. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem lintegral_add_finset_budget {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) {g : Ω → ℝ≥0∞} {f : ι → Ω → ℝ≥0∞} {w X U : ℝ} (C : ι → ℝ)
    (hw : 0 ≤ w) (hX : 0 ≤ X) (hU : 0 ≤ U) (hC : ∀ i, 0 ≤ C i)
    (hg : Measurable g) (hf : ∀ i, Measurable (f i)) (hbg : (∫⁻ x, g x ∂μ) ≤ ENNReal.ofReal (w*X))
    (hbf : ∀ i, (∫⁻ x, f i x ∂μ) ≤ ENNReal.ofReal ((w*U)*C i)) :
    (∫⁻ x, g x + ∑ i, f i x ∂μ) ≤ ENNReal.ofReal (w*(X+U*∑ i, C i)) := by
  rw [lintegral_add_left hg,lintegral_finsetSum _ (fun i _ ↦ hf i)]
  apply (add_le_add hbg (sum_le_sum (fun i _ ↦ hbf i))).trans_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg hw hU) (hC i)),
    ← mul_sum,← ENNReal.ofReal_add (mul_nonneg hw hX)
      (mul_nonneg (mul_nonneg hw hU) (sum_nonneg (fun i _ ↦ hC i)))]
  congr 1
  ring

/-- After summing all wide real-root charts, the unresolved per-bin bound is
needed only at the floor, for narrow widths, or near a positive quadratic square. -/
theorem shell_mean_after_wide_real_roots (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hY : 0 ≤ Y) :
    ∃ Z Z' C₀ v δ τ R t H J M Q V : ℝ, 0 ≤ Z ∧ 0 < Z' ∧ 0 ≤ C₀ ∧ 0 < v ∧ ∃ hδ : 0 < δ,
      0 < τ ∧ 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < M ∧ 0 < Q ∧ 0 ≤ V ∧
      (∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
        let p := rotatedFlagParameters h i θ
        p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') ∧
      ∃ C G A₀ ε D : ℝ, 1 ≤ C ∧ 1 ≤ G ∧ 0 < A₀ ∧ 0 < ε ∧ 0 ≤ D ∧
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
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i m n z (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1 : ℕ):ℝ)/v)*
          (1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
            (X+K₁*((k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2)))*r^32) := by
  classical
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,hC,hG,hA₀,hε,hD,hshell⟩ := quartic_bin_shell_mean h d hd hK hc hB hY
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,min ε 1,D,hC,hG,hA₀,lt_min hε zero_lt_one,hD,?_⟩
  intro W hW
  let root (q : Fin 5 → ℝ) := q ∈ quarticNonfloorSet ∧
    (∀ x y, 0 ≤ binaryQuarticValue q x y) ∧ HasUnitQuarticZero q
  let Root := {q : Fin 5 → ℝ // root q}
  choose axis hunit hzero using fun p : Root ↦ p.property.2.2
  choose rad coef deg hrad hcoef hroot using fun p : Root ↦ real_root_rotated_bin_mean h d hd
    (hunit p) (hzero p) p.property.2.1 (quarticNonfloorSet_not_fourthPower p.property.1)
    (c := c) hR ht hH hJ hM.le hV hG hZ'.le hC₀ hδ hQ.le hA₀ (zero_le_one.trans hB) hframes
  let W₀ (q : Fin 5 → ℝ) := if hp : root q then ball q (rad ⟨q,hp⟩) else W q
  obtain ⟨I,L₀,V₀,hL₀,hI,hcenters⟩ := hshell W₀ (by
    intro q hq hn hfour hm
    by_cases hr : root q
    · exact ⟨rad ⟨q,hr⟩,hrad _,by simp [W₀,hr]⟩
    · have hsq : IsPositiveQuadraticSquare q := hm.resolve_left (fun h ↦ hr ⟨hq,hn,h⟩)
      simpa only [W₀,dif_neg hr] using hW q hq hn hfour hsq)
  let roots := I.filter fun p ↦ root p.val
  let squares := I.filter fun p ↦ ¬root p.val
  let center (p : ↥roots) : Root := ⟨p.val.val,(mem_filter.mp p.property).2⟩
  let cR (p : ↥roots) := coef (center p)
  let dR (p : ↥roots) := deg (center p)
  let total := ∑ p : ↥roots, cR p
  let u := ∑ p : ↥roots, dR p
  let K₁ := max L₀ (max V₀ total)
  have hcR (p : ↥roots) : 0 ≤ cR p := zero_le_one.trans (hcoef (center p))
  have hK₁ : 1 ≤ K₁ := hL₀.trans (le_max_left ..)
  have htotal : total ≤ K₁ := (le_max_right ..).trans (le_max_right ..)
  have hcle (p : ↥roots) : cR p ≤ K₁ := (single_le_sum (f := cR) (fun x _ ↦ hcR x) (mem_univ p)).trans htotal
  have hdle (p : ↥roots) : dR p ≤ u := single_le_sum (f := dR) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)
  refine ⟨squares,K₁,u,hK₁,?_,?_⟩
  · intro p hp
    obtain ⟨hp',hnr⟩ := mem_filter.mp hp
    obtain ⟨hn,hfour,hm⟩ := hI p hp'
    exact ⟨hn,hfour,hm.resolve_left (fun hr ↦ hnr ⟨p.property,hn,hr⟩)⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hε' hS k b hL hwidth hR' hV' hN X hX g hg hb hlarge μ
  have hrl : r ≤ l := (div_le_one hl).mp (hε'.trans (min_le_right ..))
  have hk : 1 ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hk' : 1 ≤ (k+2:ℝ)^u := one_le_pow₀ hk
  have hK₀ := zero_le_one.trans hK₁
  have hscale : K₁ ≤ K₁*(k+2:ℝ)^u := le_mul_of_one_le_right hK₀ hk'
  have hL' := ((le_max_left L₀ (max V₀ total)).trans hscale).trans hL
  have hV'' : V₀ ≤ V' := (((le_max_left V₀ total).trans (le_max_right ..)).trans hscale).trans
    ((le_mul_of_one_le_right (mul_nonneg hK₀ (by positivity)) (one_le_pow₀ (by norm_num))).trans hV')
  have hcap (p : ↥roots) : cR p*(k+2:ℝ)^(dR p) ≤ K₁*(k+2:ℝ)^u :=
    mul_le_mul (hcle p) (pow_le_pow_right₀ hk (hdle p)) (by positivity) hK₀
  choose gr hgr hbr hentry using fun (p : ↥roots) (i : Fin 5) (m n z : ℤ) ↦
    hroot (center p) hl hl₁ hr hr₁ hrl ((hcap p).trans hL) b i m n z
  let factor := (k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2
  let g' i m n z x := g i m n z x + ∑ p : ↥roots, gr p i m n z x
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  apply hcenters hl hl₁ hr hr₁ (hε'.trans (min_le_left ..)) hS hL' hwidth hR' hV'' (by omega)
    (X := X+K₁*factor) (add_nonneg hX (mul_nonneg hK₀ hfactor)) g'
    (fun i m n z ↦ (hg i m n z).add (measurable_fun_sum _ (fun p _ ↦ hgr p i m n z)))
  · intro i m hm n hn z hz
    let j := (2:ℝ)^n
    let flag := (r^(6+4*h)*l^h/l^3)*r^32
    have hj : 0 < j := by dsimp [j]; positivity
    have hf : 0 ≤ flag := by dsimp [flag]; positivity
    have hbr' (p : ↥roots) : (∫⁻ x, gr p i m n z x ∂μ.prod volume) ≤ ENNReal.ofReal ((j*flag)*factor*cR p) := by
      apply (hbr p i m n z).trans (ENNReal.ofReal_le_ofReal ?_)
      change j*(flag*(cR p*(k+2:ℝ)^(dR p+21*b)*(1+|Real.log r|)^2)) ≤ _
      calc
        _ ≤ j*(flag*(cR p*(k+2:ℝ)^(u+21*b)*(1+|Real.log r|)^2)) := by
          have hp := hdle p
          have hcp := hcR p
          gcongr
        _ = _ := by dsimp only [factor]; ring
    have hbase := hb i m hm n hn z hz
    have hbase' : (∫⁻ x, g i m n z x ∂μ.prod volume) ≤ ENNReal.ofReal ((j*flag)*X) := by
      simpa only [j,flag,mul_assoc] using hbase
    apply (lintegral_add_finset_budget _ cR (mul_nonneg hj.le hf) hX hfactor hcR (hg i m n z)
      (fun p ↦ hgr p i m n z) hbase' hbr').trans (ENNReal.ofReal_le_ofReal ?_)
    change j*flag*(X+factor*total) ≤ j*(flag*(X+K₁*factor))
    rw [mul_assoc,mul_comm K₁ factor]
    gcongr
  · intro i F θ U P a ha x hθ hF hx hU hPr hla hal hbox S₀ m n z A j e ρ raw q hlow hhigh he hbin
      hlead hhi hnorm hρ hcase y hy hfail
    have hrest := hlarge i hθ hF hx hU hPr hla hal hbox S₀ m n z hlow hhigh he hbin hlead hhi hnorm hρ
    have hleft (hh : ENNReal.ofReal y ≤ g i m n z (F,θ)) : ENNReal.ofReal y ≤ g' i m n z (F,θ) :=
      hh.trans (le_add_of_nonneg_right bot_le)
    rcases hcase with hfloor | ⟨p,hp,hnear⟩
    · exact hleft (hrest (Or.inl hfloor) y hy hfail)
    · by_cases hrp : root p.val
      · by_cases hjlo : 1/j ≤ (k+2:ℝ)^b
        · let pp : ↥roots := ⟨p,mem_filter.mpr ⟨hp,hrp⟩⟩
          have hdist : ‖q-p.val‖ < rad (center pp) := by
            simpa only [W₀,dif_pos hrp,mem_ball,dist_eq_norm] using hnear
          have hpaid := hentry pp i m n z hθ hF hx hU hPr hla hal hbox S₀ hhigh he hρ hjlo hlead hnorm
            hdist hR' ((mul_le_mul_of_nonneg_right (hcap pp) (by positivity)).trans hV') hN hy.1.le hfail
          exact hpaid.trans ((single_le_sum (f := fun x ↦ gr x i m n z (F,θ)) (fun _ _ ↦ bot_le) (mem_univ pp)).trans
            (le_add_of_nonneg_left bot_le))
        · exact hleft (hrest (Or.inr (Or.inl (lt_of_not_ge hjlo))) y hy hfail)
      · have hnear' : q ∈ W p.val := by simpa only [W₀,dif_neg hrp] using hnear
        exact hleft (hrest (Or.inr (Or.inr ⟨p,mem_filter.mpr ⟨hp,hrp⟩,hnear'⟩)) y hy hfail)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
