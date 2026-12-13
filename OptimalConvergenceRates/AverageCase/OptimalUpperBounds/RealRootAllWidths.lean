import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealRootRotatedBinMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NarrowRealRootBinMean

/-! A real-root neighborhood with a uniform physical mean bound for every
width of a rotated signed bin. Both narrower and wider widths use the original
sampling parameters. -/

noncomputable section

open Set Metric MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1300000 in
theorem real_root_all_widths_rotated_bin_mean (h d : ℕ) (hd : 2 ≤ d) {q₀ : Fin 5 → ℝ} {e₀ : Fin 2 → ℝ}
    (hlead : 1 ≤ q₀ 0) (he : e₀ 0^2+e₀ 1^2=1) (hz : binaryQuarticValue q₀ (e₀ 0) (e₀ 1)=0)
    (hn : ∀ x y, 0 ≤ binaryQuarticValue q₀ x y) (hfour : ¬IsFourthPowerQuartic q₀)
    {R t H J M V G Z Z' C₀ c δ Q A₀ B : ℝ} (hR : 0 < R) (ht : 0 < t) (hH : 0 < H)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ' : 0 ≤ Z')
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hB : 0 ≤ B)
    (hframes : ∀ i θ, θ ∈ physicalFlagDomain h Z → ∃ U : ChartFrame (3+h),
      let p := rotatedFlagParameters h i θ
      p = (frameParameters p.1 U).1 ∧ ‖frameParameters p.1 U‖ ≤ Z') :
    ∃ (Rq K : ℝ) (p n₀ : ℕ), 0 < Rq ∧ 1 ≤ K ∧
      ∀ {l r L : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 → r ≤ l →
      let N := quarticShellTruncation h r
      n₀ ≤ N → K*(N+2:ℝ)^p ≤ L → ∀ (i : Fin 5) (m n z : ℤ),
      let A := (2:ℝ)^m
      let j := (2:ℝ)^n
      let e := j*z
      ∃ g : Form ((3+h)+1) (2*d) × PhysicalFlagSample h → ℝ≥0∞, Measurable g ∧
        (∫⁻ v, g v ∂(law ((3+h)+1) (2*d)).prod volume) ≤ ENNReal.ofReal
          (j*((r^(6+4*h)*l^h/l^3)*r^32*(K*(N+2:ℝ)^p*(1+|log r|)^2))) ∧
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
          A ≤ A₀ → 1+j+|e| ≤ G → r/(a*j)/(sqrt A*j^2) ≤ 1/L →
          1 ≤ q 0 → ‖q‖ ≤ 24 → ‖q-q₀‖ < Rq →
          ∀ {R' V' y : ℝ} {m' : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → K*(N+2:ℝ)^p*9^(N+4) ≤ V' →
            (2+(2*(8*(N+5)+1+1))^2+1)+2*(1+h)^2+((3+h)-2) ≤ m' → 0 ≤ y →
            ¬chartCertificate P.f R' y V' m' → ENNReal.ofReal y ≤ g (F,θ) := by
  obtain ⟨Rn,Kn,u,n₁,hRn,hKn,Hn⟩ := narrow_real_root_bin_failure_mean (c := c) (B := B) h d hd hlead
    he hz hn hfour hδ hR ht hH hJ hM hQ hV hG (sqrt_pos.mpr hA₀) hZ' hC₀
  obtain ⟨Rw,Kw,v,hRw,hKw,Hw⟩ := real_root_rotated_bin_mean (c := c) h d hd he hz hn hfour hR ht hH
    hJ hM hV hG hZ' hC₀ hδ hQ hA₀ hB hframes
  let T := physicalFlagDomain h Z
  have hT := physicalFlagDomain_compact h Z
  let Vflag := (volume T).toReal
  let b := u+1
  let p := max u (v+21*b)
  let K := max Kw (max (4*Kn) (Vflag*Kn))
  have hK : 1 ≤ K := hKw.trans (le_max_left ..)
  have hKn' : Kn ≤ K := (by linarith only [hKn] : Kn ≤ 4*Kn).trans ((le_max_left ..).trans (le_max_right ..))
  refine ⟨min Rn Rw,K,p,max n₁ ⌈Kn⌉₊,lt_min hRn hRw,hK,?_⟩
  intro l r L hl hl₁ hr hr₁ hrl N hN hL i m n z A j e
  have hp : 1 ≤ (N+2:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hL₀ : 0 < L := (zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hp))).trans_le hL
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  let α := sqrt A/2
  have hα : 0 < α := half_pos (sqrt_pos.mpr hA)
  have hsq : α^2 = (2:ℝ)^(m-2) := by
    change (sqrt A/2)^2 = _
    rw [div_pow,sq_sqrt hA.le,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  have grow {a : ℝ} {w : ℕ} (ha : a ≤ K) (hw : w ≤ p) : a*(N+2:ℝ)^w ≤ K*(N+2:ℝ)^p :=
    mul_le_mul ha (pow_le_pow_right₀ hp hw) (by positivity) (zero_le_one.trans hK)
  by_cases hw : 1/j ≤ (N+2:ℝ)^b
  · have hvp : v ≤ p := (Nat.le_add_right v (21*b)).trans (le_max_right ..)
    have hKw' := grow (le_max_left .. : Kw ≤ K) hvp
    obtain ⟨g,hg,hvol,Hg⟩ := Hw hl hl₁ hr hr₁ hrl (hKw'.trans hL) b i m n z
    refine ⟨g,hg,hvol.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
    · have hfac := grow (le_max_left .. : Kw ≤ K) (le_max_right u (v+21*b))
      gcongr
    · intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hhi he hρ hlead' hnorm hnear R' V' y m'
        hR' hV' hm hy hfail
      have hh := Hg hθ hF hx hU hPr hla hal hbox S hhi he hρ hw hlead' hnorm
        (hnear.trans_le (min_le_right ..)) (y := y) (m' := m') hR' ((mul_le_mul_of_nonneg_right hKw' (by positivity)).trans hV')
      have hcount : 8*(N+5)+1 ≤ 2+(2*(8*(N+5)+1+1))^2+1 := by
        have hsq' := Nat.le_mul_self (2*(8*(N+5)+1+1))
        rw [← sq] at hsq'
        omega
      exact hh (by omega) hy hfail
  · have hpow : Kn*(N+2:ℝ)^u ≤ (N+2:ℝ)^b := by
      have hN' : Kn ≤ (N:ℝ) := (Nat.le_ceil Kn).trans (by exact_mod_cast ((le_max_right ..).trans hN : ⌈Kn⌉₊ ≤ N))
      dsimp only [b]; rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hN']) (by positivity)
    have hjb : j ≤ 1/(Kn*(N+2:ℝ)^u) := by
      have hh : Kn*(N+2:ℝ)^u < 1/j := hpow.trans_lt (lt_of_not_ge hw)
      have hs := (le_div_iff₀ hj).mp hh.le
      exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hs])
    have hKb := grow hKn' (le_max_left u _)
    have hcut : 4/L ≤ 1/(Kn*(N+2:ℝ)^u) := by
      have hh := (grow ((le_max_left ..).trans (le_max_right ..) : 4*Kn ≤ K) (le_max_left u _)).trans hL
      exact (div_le_div_iff₀ hL₀ (by positivity)).mpr (by linarith only [hh])
    let Good := A ≤ A₀ ∧ 1+j+|e| ≤ G ∧ r/(l*α*j^3) ≤ 1/(Kn*(N+2:ℝ)^u)
    by_cases ok : Good
    · have hα' : α ≤ sqrt A₀ := (by dsimp only [α]; linarith only [sqrt_nonneg A] : α ≤ sqrt A).trans (sqrt_le_sqrt ok.1)
      obtain ⟨g,hg,hvol,Hg⟩ := Hn hl hl₁ hr hr₁ hrl hj hα hα' e ok.2.1 ((le_max_left ..).trans hN)
        hjb ok.2.2 volume hT.measurableSet (rotatedFlagParameters h i) (measurable_rotatedFlagParameters h i) (hframes i)
      refine ⟨g,hg,?_,?_⟩
      · apply hvol.trans
        rw [← ENNReal.ofReal_toReal hT.measure_ne_top,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        apply ENNReal.ofReal_le_ofReal
        let sh := (r^(6+4*h)*l^h/l^3)*r^32
        calc
          _ = j*(sh*((Vflag*Kn)*(N+2:ℝ)^u*(1+|log r|)^2)) := by dsimp only [sh,Vflag,T,N]; ring
          _ ≤ _ := by
            have hh := grow ((le_max_right ..).trans (le_max_right ..) : Vflag*Kn ≤ K) (le_max_left u _)
            change _ ≤ j*(sh*(K*(N+2:ℝ)^p*(1+|log r|)^2))
            have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
            gcongr
      · intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hhi he hρ hlead' hnorm hnear R' V' y m'
          hR' hV' hm hy hfail
        have hh := Hg θ hθ U hx hU S hPr hla hal hF hbox
        rw [hsq] at hh
        have hgeom : K*(N+2:ℝ)^p ≤ K*(N+2:ℝ)^p*9^(N+4) := le_mul_of_one_le_right
          (by positivity [zero_le_one.trans hK]) (one_le_pow₀ (by norm_num))
        exact hh hlead' hnorm (hnear.trans_le (min_le_left ..)) hR' (hKb.trans (hgeom.trans hV')) hm hy hfail
    · refine ⟨0,measurable_zero,by simp,?_⟩
      intro F θ U P a ha x hθ hF hx hU hPr hla hal hbox S q hhi he hρ
      exact (ok ⟨hhi,he,(rotated_signed_shell_ratio hr hl ha hj hA hL₀ hal hρ).trans hcut⟩).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
