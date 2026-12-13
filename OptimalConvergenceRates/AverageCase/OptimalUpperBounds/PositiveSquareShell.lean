import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealRootAllWidths
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MinimumWidthShell

/-! All real-root neighborhoods and all minimum-width bins in the physical
shell integral satisfy the sharp mean estimate. Only neighborhoods of squares
of positive definite quadratics appear in the remaining local hypothesis. -/

noncomputable section

open Set Metric MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1800000 in
theorem shell_mean_near_positive_quadratic_squares (h d : ℕ) (hd : 2 ≤ d) {K c B Y : ℝ}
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
      ∃ (I : Finset quarticNonfloorSet) (K₁ : ℝ) (u n₀ : ℕ), 1 ≤ K₁ ∧
        (∀ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ ¬IsFourthPowerQuartic p.val ∧
          IsPositiveQuadraticSquare p.val) ∧
      ∀ {l r S R' V' L : ℝ} {N : ℕ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
        r/l ≤ ε → τ⁻¹ ≤ S →
      let k := quarticShellTruncation h r
      n₀ ≤ k → K₁*(k+2:ℝ)^u ≤ L → 800*L^2*(r/l) ≤ min 1 (j₀^6/256) → R' ≤ pathRadiusFraction c (3+h)*r →
        K₁*(k+2:ℝ)^u*9^(k+4) ≤ V' → 327+(2+(2*(8*(k+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ N →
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
          1 ≤ q 0 → q 0 ≤ 2 → ‖q‖ ≤ 24 → ρ ≤ 1/(16*L) → (∃ p ∈ I, q ∈ W p.val) →
          ∀ y ∈ Ioo (0 : ℝ) (Y*r^4), ¬chartCertificate P.f R' y V' N → ENNReal.ofReal y ≤ g i m n z (F,θ)) →
      let μ := law ((3+h)+1) (2*d)
      (∫⁻ y in Ioo (0 : ℝ) (Y*r^4), μ (separatedShellFailure K c B r R' y V' S (2*l) N)) ≤
        ENNReal.ofReal ((D+5*((((3+h)+1 : ℕ):ℝ)/v)*
          (1+2*((|Real.log (r/l)|+Real.log C)/Real.log 2))^2*(C+2*G)*
            (X+D₁*(16*L)^12*(1+|Real.log r|)+K₁*((k+2:ℝ)^u*(1+|Real.log r|)^2)))*r^32) := by
  classical
  obtain ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,
    hframes,C,G,A₀,ε,D,hC,hG,hA₀,hε,hD,hshell⟩ := quartic_bin_shell_mean h d hd hK hc hB hY
  obtain ⟨Lg,Vg,j₀,Dg,hLg,hj₀,hDg,Hfloor⟩ :=
    narrow_horizontal_growth_bin_mean h d hd (c := c) (B := B) hδ hR ht hH hJ hM.le hQ.le hG hA₀ hC₀ hV Z' hZ'.le hframes
  refine ⟨Z,Z',C₀,v,δ,τ,R,t,H,J,M,Q,V,hZ,hZ',hC₀,hv,hδ,hτ,hR,ht,hH,hJ,hM,hQ,hV,hframes,
    C,G,A₀,min ε 1,D,j₀,Dg*(Real.sqrt A₀)^17,hC,hG,hA₀,lt_min hε zero_lt_one,hD,hj₀,by positivity,?_⟩
  intro W hW
  let root (q : Fin 5 → ℝ) := q ∈ quarticNonfloorSet ∧
    (∀ x y, 0 ≤ binaryQuarticValue q x y) ∧ HasUnitQuarticZero q
  let Root := {q : Fin 5 → ℝ // root q}
  choose axis hunit hzero using fun p : Root ↦ p.property.2.2
  choose rad coef deg first hrad hcoef Hr using fun p : Root ↦ real_root_all_widths_rotated_bin_mean h d hd
    p.property.1.1 (hunit p) (hzero p) p.property.2.1 (quarticNonfloorSet_not_fourthPower p.property.1)
    (c := c) hR ht hH hJ hM.le hV hG hZ'.le hC₀ hδ hQ.le hA₀ (zero_le_one.trans hB) hframes
  let neighborhoods (q : Fin 5 → ℝ) := if hp : root q then ball q (rad ⟨q,hp⟩) else W q
  obtain ⟨I,L₀,V₀,hL₀,hI,Hbase⟩ := hshell neighborhoods (by
    intro q hq hn hfour hm
    by_cases hr : root q
    · exact ⟨rad ⟨q,hr⟩,hrad _,by simp [neighborhoods,hr]⟩
    · simpa only [neighborhoods,dif_neg hr] using hW q hq hn hfour (hm.resolve_left (fun h ↦ hr ⟨hq,hn,h⟩)))
  let roots := I.filter fun p ↦ root p.val
  let squares := I.filter fun p ↦ ¬root p.val
  let center (p : ↥roots) : Root := ⟨p.val.val,(mem_filter.mp p.property).2⟩
  let cR (p : ↥roots) := coef (center p)
  let total := ∑ p : ↥roots, cR p
  let u := ∑ p : ↥roots, deg (center p)
  let n₀ := ∑ p : ↥roots, first (center p)
  let K₁ := max (max L₀ V₀) (max (max Lg Vg) total)
  have hcR (p : ↥roots) : 0 ≤ cR p := zero_le_one.trans (hcoef (center p))
  have hK₁ : 1 ≤ K₁ := hL₀.trans ((le_max_left ..).trans (le_max_left ..))
  have htotal : total ≤ K₁ := (le_max_right ..).trans (le_max_right ..)
  have hcle (p : ↥roots) : cR p ≤ K₁ := (single_le_sum (f := cR) (fun x _ ↦ hcR x) (mem_univ p)).trans htotal
  have hdle (p : ↥roots) : deg (center p) ≤ u := single_le_sum (f := fun p ↦ deg (center p)) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)
  have hnle (p : ↥roots) : first (center p) ≤ n₀ := single_le_sum (f := fun p ↦ first (center p)) (fun _ _ ↦ Nat.zero_le _) (mem_univ p)
  refine ⟨squares,K₁,u,n₀,hK₁,?_,?_⟩
  · intro p hp
    obtain ⟨hp',hnr⟩ := mem_filter.mp hp
    obtain ⟨hn,hfour,hm⟩ := hI p hp'
    exact ⟨hn,hfour,hm.resolve_left (fun hr ↦ hnr ⟨p.property,hn,hr⟩)⟩
  intro l r S R' V' L N hl hl₁ hr hr₁ hεr hS k hk₀ hL hwidth hR' hV' hN X hX g hg hgvol Hsq μ
  have hrl := (div_le_one hl).mp (hεr.trans (min_le_right ..))
  have hk : 1 ≤ (k+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hK₀ := zero_le_one.trans hK₁
  have hscale : K₁ ≤ K₁*(k+2:ℝ)^u := le_mul_of_one_le_right hK₀ (one_le_pow₀ hk)
  have hVL : K₁ ≤ V' := hscale.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans hV')
  have hLL := hscale.trans hL
  have hLg' : Lg ≤ L := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_right ..).trans hLL))
  have hVg' : Vg ≤ V' := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_right ..).trans hVL))
  have hcap (p : ↥roots) : cR p*(k+2:ℝ)^(deg (center p)) ≤ K₁*(k+2:ℝ)^u :=
    mul_le_mul (hcle p) (pow_le_pow_right₀ hk (hdle p)) (by positivity) hK₀
  choose gr hgr hbr Hentry using fun (p : ↥roots) (i : Fin 5) (m n z : ℤ) ↦
    Hr (center p) hl hl₁ hr hr₁ hrl ((hnle p).trans hk₀) ((hcap p).trans hL) i m n z
  let floorScale := (Real.sqrt A₀)^17*(16*L)^12
  have hLpos : 0 < L := (zero_lt_one.trans_le hLg).trans_le hLg'
  have hflo : 0 ≤ floorScale := by dsimp only [floorScale]; positivity
  choose gf hgf hbf Hfloor' using fun (i : Fin 5) (m n z : ℤ) ↦ Hfloor hl hl₁ hr hr₁ hrl hLg' hflo i m n z
  let floorCost := Dg*floorScale*(1+|Real.log r|)
  let factor := (k+2:ℝ)^u*(1+|Real.log r|)^2
  have hfc : 0 ≤ floorCost := by dsimp only [floorCost]; positivity
  have hf : 0 ≤ factor := by dsimp only [factor]; positivity
  let localMajorant i m n z x := (g i m n z x+gf i m n z x)+∑ p : ↥roots, gr p i m n z x
  have H := Hbase (N := N) hl hl₁ hr hr₁ (hεr.trans (min_le_left ..)) hS
    ((le_max_left ..).trans ((le_max_left ..).trans hLL)) (hwidth.trans (min_le_left ..)) hR'
    ((le_max_right ..).trans ((le_max_left ..).trans hVL)) (by omega)
    (X := X+floorCost+K₁*factor) (by positivity) localMajorant
    (fun i m n z ↦ ((hg i m n z).add (hgf i m n z)).add (measurable_fun_sum _ (fun p _ ↦ hgr p i m n z)))
  apply (H ?_ ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · intro i m hm n hn z hz
    let j := (2:ℝ)^n
    let sh := (r^(6+4*h)*l^h/l^3)*r^32
    have hj : 0 < j := by dsimp only [j]; positivity
    have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
    have hbase : (∫⁻ x, (g i m n z x+gf i m n z x) ∂μ.prod volume) ≤ ENNReal.ofReal ((j*sh)*(X+floorCost)) := by
      rw [lintegral_add_left (hg i m n z)]
      apply (add_le_add (hgvol i m hm n hn z hz) (hbf i m n z)).trans_eq
      change ENNReal.ofReal (j*(sh*X))+ENNReal.ofReal (j*(sh*floorCost)) = _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hroot (p : ↥roots) : (∫⁻ x, gr p i m n z x ∂μ.prod volume) ≤ ENNReal.ofReal ((j*sh)*factor*cR p) := by
      apply (hbr p i m n z).trans (ENNReal.ofReal_le_ofReal ?_)
      change j*(sh*(cR p*(k+2:ℝ)^(deg (center p))*(1+|Real.log r|)^2)) ≤ _
      calc
        _ ≤ j*(sh*(cR p*(k+2:ℝ)^u*(1+|Real.log r|)^2)) := by
          have hd' := hdle p
          have hc' := hcR p
          gcongr
        _ = _ := by dsimp only [factor]; ring
    apply (lintegral_add_finset_budget _ cR (mul_nonneg hj.le hsh) (add_nonneg hX hfc) hf hcR
      ((hg i m n z).add (hgf i m n z)) (fun p ↦ hgr p i m n z) hbase hroot).trans (ENNReal.ofReal_le_ofReal ?_)
    change j*sh*((X+floorCost)+factor*total) ≤ j*(sh*(X+floorCost+K₁*factor))
    rw [mul_assoc,mul_comm K₁ factor]
    gcongr
  · intro i F θ U P a ha x hθ hF hx hU hPr hla hal hbox S₀ m n z A j e ρ raw q hlow hhigh he hbin
      hlead hhi hnorm hρ hcase y hy hfail
    have hj : 0 < j := by dsimp only [j]; positivity
    have hA : 0 < A := by dsimp only [A]; positivity
    by_cases hflo : 1/(16*L) < ρ
    · have hsmall := narrow_floor_width_le hr hl hla hA hj hj₀.le (hLg.trans hLg') hlow
        (hwidth.trans (min_le_right ..)) hflo
      have hpaid := Hfloor' i m n z hθ hF hx hU hPr hla hal hbox S₀ hhigh he hρ hlead hnorm hsmall
        (narrow_floor_growth_budget hr hl hla hA hhigh hj (hLg.trans hLg') hflo) hR' hVg' (by omega) hy.1.le hfail
      exact hpaid.trans ((le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le))
    · obtain ⟨p,hp,hnear⟩ := hcase.resolve_left hflo
      by_cases hrp : root p.val
      · let pp : ↥roots := ⟨p,mem_filter.mpr ⟨hp,hrp⟩⟩
        have hdist : ‖q-p.val‖ < rad (center pp) := by
          simpa only [neighborhoods,dif_pos hrp,mem_ball,dist_eq_norm] using hnear
        have hpaid := Hentry pp i m n z hθ hF hx hU hPr hla hal hbox S₀ hhigh he hρ hlead hnorm hdist
          hR' ((mul_le_mul_of_nonneg_right (hcap pp) (by positivity)).trans hV') (by dsimp only [k] at hN; omega) hy.1.le hfail
        exact hpaid.trans ((single_le_sum (f := fun v ↦ gr v i m n z (F,θ)) (fun _ _ ↦ bot_le) (mem_univ pp)).trans
          (le_add_of_nonneg_left bot_le))
      · have hnear' : q ∈ W p.val := by simpa only [neighborhoods,dif_neg hrp] using hnear
        have hpaid := Hsq i hθ hF hx hU hPr hla hal hbox S₀ m n z hlow hhigh he hbin hlead hhi hnorm
          (le_of_not_gt hflo) ⟨p,mem_filter.mpr ⟨hp,hrp⟩,hnear'⟩ y hy hfail
        exact hpaid.trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  · dsimp only [floorCost,floorScale,factor]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
