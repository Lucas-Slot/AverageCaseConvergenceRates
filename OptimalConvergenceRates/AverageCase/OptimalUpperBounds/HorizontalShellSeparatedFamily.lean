import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellAnalyticPackets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPreparedVariation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPacketReflection

/-! # The separated alternatives for a nonnegative prepared quartic -/

noncomputable section

open Set Metric
open scoped ComplexOrder ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds


/-- Two separated, bounded holomorphic quadratic packets belonging to the actual
ordered roots after horizontal centering and rescaling. -/
def HorizontalPacketLift (a : ℂ → Fin 4 → ℂ) (c Δ T : ℝ) (r : Fin 4 → ℂ) : Prop :=
  let d : ℂ := (Δ:ℂ)/2
  let x := horizontalRootPacketCoeffs (fun i ↦ (r i-(c:ℂ))/d)
  ∃ ε > 0, HorizontalQuadraticChart x ε ∧ ∃ b : ℂ → Fin 4 → ℂ,
    b 0 = x ∧ AnalyticOnNhd ℂ b (ball 0 T) ∧ ∀ y ∈ ball (0:ℂ) T,
      horizontalQuadraticProduct (b y) = horizontalClusterCoefficients (a y) c d ∧
      dist (b y) x < 2 ∧ ∀ t : ℂ, t^2+b y 1*t+b y 0 = 0 → t^2+b y 3*t+b y 2 ≠ 0


/-- Undoing a separated chart gives physical monic quadratics with bounded
coefficients even when the cluster diameter tends to zero. -/
theorem HorizontalPacketLift.physical_factors {a : ℂ → Fin 4 → ℂ} {c Δ T : ℝ} {roots : Fin 4 → ℂ}
    (h : HorizontalPacketLift a c Δ T roots) (hΔ : 0 < Δ)
    (hsmall : ∀ y ∈ ball (0:ℂ) T, ∀ i, ‖a y i‖ ≤ 1/64) :
    ∃ l r : ℂ → Fin 2 → ℂ, AnalyticOnNhd ℂ l (ball 0 T) ∧ AnalyticOnNhd ℂ r (ball 0 T) ∧
      ∀ y ∈ ball (0:ℂ) T, (∀ t, horizontalMonicValue (a y) t =
        (t^2+l y 1*t+l y 0)*(t^2+r y 1*t+r y 0)) ∧
      (∀ t : ℂ, t^2+l y 1*t+l y 0 = 0 → t^2+r y 1*t+r y 0 ≠ 0) ∧
      (‖l y 1‖ ≤ 1 ∧ ‖l y 0‖ ≤ 1/4) ∧ (‖r y 1‖ ≤ 1 ∧ ‖r y 0‖ ≤ 1/4) := by
  obtain ⟨ε,hε,hc,b,hb₀,hb,hfac⟩ := h
  let d : ℂ := (Δ:ℂ)/2
  have hd : d ≠ 0 := div_ne_zero (by exact_mod_cast hΔ.ne') (by norm_num)
  let Q (i j : Fin 4) (y : ℂ) := horizontalOriginalQuadratic (c:ℂ) d (b y i) (b y j)
  have an (i j : Fin 4) : AnalyticOnNhd ℂ (Q i j) (ball 0 T) := by
    intro y hy
    have H (k : Fin 4) := analyticAt_pi_iff.mp (hb y hy) k
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k <;> dsimp [Q,horizontalOriginalQuadratic] <;> fun_prop (disch := assumption)
  refine ⟨Q 1 0,Q 3 2,an 1 0,an 3 2,?_⟩
  intro y hy
  obtain ⟨he,_,hs⟩ := hfac y hy
  have hp := horizontal_original_packet_product (c:ℂ) d hd he
  refine ⟨hp,horizontal_original_packet_disjoint (b y) (c:ℂ) d hd hs,?_,?_⟩
  · apply horizontal_monic_factor_coefficients (hsmall y hy)
    intro z hz
    exact (hp z).trans (by change (_+_+Q 1 0 y 0)*_ = 0; rw [hz,zero_mul])
  · apply horizontal_monic_factor_coefficients (hsmall y hy)
    intro z hz
    exact (hp z).trans (by change _*(_+_+Q 3 2 y 0) = 0; rw [hz,mul_zero])


/-- Either conjugation-compatible ordering continues whenever the centered coefficients
stay in a fixed neighborhood on the transverse disk. -/
theorem horizontal_pair_lift_of_centered_coefficients :
    ∃ ε > 0, ∀ {a : ℂ → Fin 4 → ℂ}, AnalyticOnNhd ℂ a (ball 0 1) →
    ∀ {p q : ℂ}, 0 ≤ p.im → 0 ≤ q.im →
    (∀ z, horizontalMonicValue (a 0) z = (z-p)*(z-conj p)*(z-q)*(z-conj q)) →
    let Δ := max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖
    0 < Δ → ∀ {T : ℝ}, 0 < T → T ≤ 1 →
    (∀ y ∈ ball (0:ℂ) T, horizontalClusterCoefficients (a y) p.re ((Δ:ℂ)/2) ∈
      ball (horizontalClusterCoefficients (a 0) p.re ((Δ:ℂ)/2)) ε) →
      HorizontalPacketLift a p.re Δ T ![p,conj p,q,conj q] ∨
      HorizontalPacketLift a p.re Δ T ![p,q,conj p,conj q] := by
  obtain ⟨ε,hε,H⟩ := horizontal_centered_packet_charts
  refine ⟨ε,hε,?_⟩
  intro a ha p q hpi hqi he Δ hΔ T hT hT₁ hmem
  let d : ℝ := Δ/2
  let u (z : ℂ) := (z-(p.re:ℂ))/(d:ℂ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdc : (d:ℂ) = (Δ:ℂ)/2 := by simp [d]
  have hi (z : ℂ) (hz : 0 ≤ z.im) : 0 ≤ (u z).im := by simpa [u] using div_nonneg hz hd.le
  have hnorm : max ‖u p‖ ‖u q‖ = 2 := horizontal_centered_normalized_norm p q hd (by dsimp [d,Δ]; ring)
  have hcharts := H (p:=u p) (q:=u q) (by simp [u]) (hi p hpi) (hi q hqi) hnorm
  have conjU (z : ℂ) : conj (u z) = u (conj z) := by simp [u]
  have e₁ : ![u p,conj (u p),u q,conj (u q)] = fun i ↦ u (![p,conj p,q,conj q] i) := by
    funext i; fin_cases i <;> simp [conjU]
  have e₂ : ![u p,u q,conj (u p),conj (u q)] = fun i ↦ u (![p,q,conj p,conj q] i) := by
    funext i; fin_cases i <;> simp [conjU]
  have lift (r : Fin 4 → ℂ)
      (hpair : ∀ z, horizontalMonicValue (a 0) z = ∏ i, (z-r i))
      (hchart : HorizontalQuadraticChart (horizontalRootPacketCoeffs (fun i ↦ u (r i))) ε) :
      HorizontalPacketLift a p.re Δ T r := by
    simp only [u,hdc] at hchart
    have hd' : (Δ:ℂ)/2 ≠ 0 := div_ne_zero (by exact_mod_cast hΔ.ne') (by norm_num)
    refine ⟨ε,hε,hchart,?_⟩
    apply horizontal_chart_factor_family hT hchart
      (horizontal_cluster_coefficients_analytic ha p.re ((Δ:ℂ)/2) hT₁)
      (horizontal_cluster_packet_coefficients _ _ hd' hpair)
    exact hmem
  rw [e₁,e₂] at hcharts
  rcases hcharts with H₁ | H₂
  · left
    apply lift _ _ H₁
    intro z; rw [he z,Fin.prod_univ_four]; rfl
  · right
    apply lift _ _ H₂
    intro z; rw [he z,Fin.prod_univ_four]; dsimp; ring


theorem horizontal_pair_center_data {a : Fin 4 → ℂ} {p q : ℂ} (hp : ‖p‖ ≤ 1/2) (hq : ‖q‖ ≤ 1/2)
    (he : ∀ z, horizontalMonicValue a z = (z-p)*(z-conj p)*(z-q)*(z-conj q)) :
    let Δ := max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖
    |p.re| ≤ 1/2 ∧ Δ ≤ 1 ∧ ∃ r : Fin 4 → ℂ, (∀ i, dist (p.re:ℂ) (r i) ≤ Δ) ∧
      ∀ z, horizontalMonicValue a z = ∏ i, (z-r i) := by
  intro Δ
  have hc := (Complex.abs_re_le_norm p).trans hp
  have hC : ‖(p.re:ℂ)‖ ≤ 1/2 := by simpa [Real.norm_eq_abs] using hc
  have span (z : ℂ) (hz : ‖z‖ ≤ 1/2) : ‖z-(p.re:ℂ)‖ ≤ 1 := by linarith [norm_sub_le z (p.re:ℂ)]
  refine ⟨hc,max_le (span p hp) (span q hq),![p,conj p,q,conj q],fun i ↦ ?_,fun z ↦ ?_⟩
  · apply horizontal_root_pair_enclosed p q
    fin_cases i <;> simp
  · rw [he z,Fin.prod_univ_four]; rfl


/-- A nonzero root diameter forces persistence of one of the two analytic quadratic
pairings throughout every transverse disk of size at most a fixed multiple of its square. -/
theorem horizontal_prepared_pair_alternative :
    ∃ k > 0, ∀ {a : ℂ → Fin 4 → ℂ}, AnalyticOnNhd ℂ a (ball 0 1) →
    (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ i, ‖a y i‖ ≤ 1) →
    (∀ s w : ℝ, |s| ≤ 3/4 → |w| ≤ 1/2 → 0 ≤ horizontalMonicValue (a w) s) →
    ∀ {p q : ℂ}, 0 ≤ p.im → 0 ≤ q.im → ‖p‖ ≤ 1/2 → ‖q‖ ≤ 1/2 →
    (∀ z, horizontalMonicValue (a 0) z = (z-p)*(z-conj p)*(z-q)*(z-conj q)) →
    let Δ := max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖
    ∀ {T : ℝ}, 0 < T → T ≤ k*Δ^2 →
      HorizontalPacketLift a p.re Δ T ![p,conj p,q,conj q] ∨
      HorizontalPacketLift a p.re Δ T ![p,q,conj p,conj q] := by
  obtain ⟨ε,hε,H⟩ := horizontal_pair_lift_of_centered_coefficients
  let k := min (1/4) (ε/51200000)
  refine ⟨k,lt_min (by norm_num) (by positivity),?_⟩
  intro a ha hB hn p q hpi hqi hp hq he Δ T hT hscale
  obtain ⟨hc,hΔ₁,r,hr,hfac⟩ := horizontal_pair_center_data hp hq he
  have hΔ₀ : 0 ≤ Δ := (norm_nonneg _).trans (le_max_left ..)
  have hΔ : 0 < Δ := by
    by_contra! h
    have hz := le_antisymm h hΔ₀
    rw [hz] at hscale
    simp at hscale
    linarith
  obtain ⟨hT₁,hT₂,hTs⟩ := horizontal_cluster_width_small hε hΔ hΔ₁ hscale
  apply H ha hpi hqi he hΔ hT (by linarith)
  intro y hy
  exact horizontal_cluster_coefficient_mem hΔ hT.le hT₂ hTs (fun z hz ↦
    horizontal_prepared_value_variation ha hB hn hc hΔ hΔ₁ hT₁ hr hfac hz (mem_ball_zero_iff.mp hy).le)


/-- The order of the two physical packets is the same on every real slice of the strip. -/
theorem HorizontalPacketLift.physical_reflected_factors {a : ℂ → Fin 4 → ℂ} {c Δ T : ℝ}
    {roots : Fin 4 → ℂ} (h : HorizontalPacketLift a c Δ T roots) (hΔ : 0 < Δ) (hT : 0 < T)
    (hsmall : ∀ y ∈ ball (0:ℂ) T, ∀ i, ‖a y i‖ ≤ 1/64)
    (hr : ∀ y ∈ ball (0:ℂ) T, ∀ i, conj (a (conj y) i) = a y i) (swap : Bool)
    (hbase : let x := horizontalRootPacketCoeffs (fun i ↦ (roots i-(c:ℂ))/((Δ:ℂ)/2))
      horizontalPacketReflect swap x = x) :
    ∃ l r : ℂ → Fin 2 → ℂ, AnalyticOnNhd ℂ l (ball 0 T) ∧ AnalyticOnNhd ℂ r (ball 0 T) ∧
      (∀ y ∈ ball (0:ℂ) T, (∀ t, horizontalMonicValue (a y) t =
        (t^2+l y 1*t+l y 0)*(t^2+r y 1*t+r y 0)) ∧
      (∀ t : ℂ, t^2+l y 1*t+l y 0 = 0 → t^2+r y 1*t+r y 0 ≠ 0) ∧
      (‖l y 1‖ ≤ 1 ∧ ‖l y 0‖ ≤ 1/4) ∧ (‖r y 1‖ ≤ 1 ∧ ‖r y 0‖ ≤ 1/4)) ∧
      ∀ y : ℝ, (y:ℂ) ∈ ball 0 T → ∀ i,
        if swap then conj (l y i) = r y i else (l y i).im = 0 ∧ (r y i).im = 0 := by
  obtain ⟨ε,_,hc,b,hb₀,hb,hfac⟩ := h
  let d : ℝ := Δ/2
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (by dsimp [d]; positivity : d ≠ 0)
  let Q (i j : Fin 4) (y : ℂ) := horizontalOriginalQuadratic (c:ℂ) (d:ℂ) (b y i) (b y j)
  have he (y : ℂ) (hy : y ∈ ball 0 T) : horizontalQuadraticProduct (b y) =
      horizontalClusterCoefficients (a y) c d := by simpa [d] using (hfac y hy).1
  have an (i j : Fin 4) : AnalyticOnNhd ℂ (Q i j) (ball 0 T) := by
    intro y hy
    have H (k : Fin 4) := analyticAt_pi_iff.mp (hb y hy) k
    apply analyticAt_pi_iff.mpr
    intro k
    fin_cases k <;> dsimp [Q,horizontalOriginalQuadratic] <;> fun_prop (disch := assumption)
  refine ⟨Q 1 0,Q 3 2,an 1 0,an 3 2,?_,?_⟩
  · intro y hy
    have hp := horizontal_original_packet_product (c:ℂ) d hd (he y hy)
    refine ⟨hp,horizontal_original_packet_disjoint (b y) (c:ℂ) d hd (hfac y hy).2.2,?_,?_⟩
    · apply horizontal_monic_factor_coefficients (hsmall y hy)
      intro z hz
      exact (hp z).trans (by change (_+_+Q 1 0 y 0)*_ = 0; rw [hz,zero_mul])
    · apply horizontal_monic_factor_coefficients (hsmall y hy)
      intro z hz
      exact (hp z).trans (by change _*(_+_+Q 3 2 y 0) = 0; rw [hz,mul_zero])
  · intro y hy i
    have H := horizontal_normalized_packet_reflection hT swap c d hbase hc hb hb₀ he hr hy
    simp only [Complex.conj_ofReal] at H
    cases swap
    · have R (k : Fin 4) : conj (b y k) = b y k := congrFun H k
      have Z (k j : Fin 4) : conj (Q k j y i) = Q k j y i := by
        simpa [Q,R] using horizontalOriginalQuadratic_conjugate c d (b y k) (b y j) i
      exact ⟨Complex.conj_eq_iff_im.mp (Z 1 0),Complex.conj_eq_iff_im.mp (Z 3 2)⟩
    · have R₀ : conj (b y 0) = b y 2 := congrFun H 2
      have R₁ : conj (b y 1) = b y 3 := congrFun H 3
      simpa [Q,R₀,R₁] using horizontalOriginalQuadratic_conjugate c d (b y 1) (b y 0) i

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
