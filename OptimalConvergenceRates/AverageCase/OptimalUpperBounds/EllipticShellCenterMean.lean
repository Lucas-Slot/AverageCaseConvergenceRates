import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalEllipticRadialBin

/-! # Prepared elliptic centers in the physical shell mean

The center of an individual sample may be chosen at arbitrarily fine mesh size.
Fatou's lemma gives one measurable height bound for all such centers. Summing over
prescribed outer restart points and radial bins keeps their cardinalities explicit. -/

noncomputable section

open Set Metric MeasureTheory Real Filter Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- All sufficiently close centers satisfy the true Taylor, slope, and failed-growth
tests. The allowed center thickness may depend on the sampled function. -/
def EllipticRadialBin.preparedCenter (bin : EllipticRadialBin) {D : ℝ} (frame : EllipticCubicFrame D)
    (K τ ρ P₀ ℓ : ℝ) (x₀ : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ x : Fin 2 → ℝ, ‖x‖ ≤ P₀ ∧ ∃ ε > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ε →
    ∀ z : Fin 2 → ℝ, ‖x-z‖ ≤ Δ →
    let F₀ := microProfile f (x₀+ℓ • z) ℓ
    (fun i ↦ binaryTaylorRow i F₀ 0) ∈ bin.window frame K τ ρ Δ ∧
    ‖WithLp.toLp 2 (slopeCoefficients F₀ 0)‖ ≤ bin.slopeRadius K τ ρ ∧
    ¬HasQuadraticGrowth (fun v ↦ F₀ (WithLp.ofLp v)) (tiltSamplingDisk (K*ρ)) (K*τ*ρ^3) 0

set_option maxHeartbeats 850000 in
theorem elliptic_shell_prepared_center_mean (h d : ℕ) (hd : 2 ≤ d)
    {δ c B R t H J M Q V G Z C₀ A₀ X P₀ D K T₀ : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hA₀ : 0 < A₀) (hX : 0 ≤ X) (hP₀ : 0 ≤ P₀)
    (hD : 0 < D) (hK : 0 < K) (hT₀ : 0 < T₀)
    (leading : {u : ℝ // 0 < u} := ⟨1,zero_lt_one⟩) :
    ∃ η V₀ C : ℝ, 0 < η ∧ 0 ≤ C ∧
    ∀ {l r j α ℓ : ℝ}, 0 < l → 2*l ≤ 1 → (hr : 0 < r) → r ≤ 1/2 →
      (hj : 0 < j) → 0 < α → 0 < ℓ → r ≤ α*j^2 → α*j^2 ≤ A₀ →
    ∀ e : ℝ, 1+j+|e| ≤ G → r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η →
    ∀ (I : Finset (Fin 2 → ℝ)) {Zg : ℝ}, (I.card : ℝ)*j ≤ Zg →
    let τ := T₀*ℓ*r/(l*α*j^3)
    ∀ (n : ℕ) (ρ : Fin n → ℝ) (bin : Fin n → EllipticRadialBin) (frame : Fin n → EllipticCubicFrame D),
      (∀ i, 0 < ρ i ∧ K*τ*(ρ i)^3 ≤ 1 ∧ (bin i).admissible K τ (ρ i)) →
      (∀ x ∈ I, ∀ i, ‖x‖+ℓ*(P₀+K*ρ i) ≤ X) →
    ∀ {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν] {T : Set Θ}, MeasurableSet T →
    ∀ p : Θ → AffineParameters (3+h), Measurable p →
    (∀ θ ∈ T, ∃ U : ChartFrame (3+h), p θ = (frameParameters (p θ).1 U).1 ∧ ‖frameParameters (p θ).1 U‖ ≤ Z) →
    ∃ g : Form ((3+h)+1) (2*d) × Θ → ℝ≥0∞, Measurable g ∧
      (∫⁻ z, g z ∂(law ((3+h)+1) (2*d)).prod ν) ≤ ν T *
        ENNReal.ofReal ((n:ℝ)*Zg*C*((r^(6+4*h)*l^h/l^3)*r^32)*α^17*j^13*(ℓ/j)^34*(1+|log r|)) ∧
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
        ∀ x ∈ I, ∀ i, (bin i).preparedCenter (frame i) K τ (ρ i) P₀ ℓ x f →
        y ≤ (2*δ^2*α^2*r^4*ℓ^4*τ)*(K*(ρ i)^5) → ENNReal.ofReal y ≤ g (F,θ) := by
  classical
  obtain ⟨η,V₀,C,hη,hC,Hbin⟩ :=
    physical_elliptic_radial_bin_mean h d hd (c := c) (B := B) hδ hR ht hH hJ hM hQ hV
      hG hZ hC₀ hA₀ hX hP₀ hD hK hT₀ leading
  refine ⟨η,V₀,C,hη,hC,?_⟩
  intro l r j α ℓ hl hl₁ hr hr₁ hj hα hℓ hrh hscale e he hσ hsc I Zg hcard τ n ρ bin
    frame hadm hdomain Θ _ ν _ T hT p hp hframe
  let Δ (m : ℕ) := 1/((m:ℝ)+1)
  have hΔ (m) : 0 < Δ m := by dsimp only [Δ]; positivity
  have hΔ₁ (m) : Δ m ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])
  have hΔlim : Tendsto Δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg hmean Hentry using fun (x : ↥I) (i : Fin n) (m : ℕ) ↦
    Hbin hl hl₁ hr hr₁ hj hα hℓ (hadm i).1 (hΔ m) (hΔ₁ m) hrh hscale e he hσ hsc x.val
      (hdomain x.val x.property i) (hadm i).2.1 (bin i) (hadm i).2.2 (frame i) ν hT p hp hframe
  let Ω := Form ((3+h)+1) (2*d) × Θ
  let μ := (law ((3+h)+1) (2*d)).prod ν
  let single (u : ↥I × Fin n) (ω : Ω) := liminf (fun m ↦ g u.1 u.2 m ω) atTop
  have hs (u : ↥I × Fin n) : Measurable (single u) := Measurable.liminf (hg u.1 u.2)
  let A := (r^(6+4*h)*l^h/l^3)*r^32
  let budget := C*A*α^17*j^14*(ℓ/j)^34*(1+|log r|)
  have hh (u : ↥I × Fin n) : (∫⁻ ω, single u ω ∂μ) ≤ ν T*ENNReal.ofReal budget :=
    (lintegral_liminf_le (hg u.1 u.2)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall (hmean u.1 u.2)).frequently)
  have hreal : ((Fintype.card (↥I × Fin n) : ℕ) : ℝ)*budget ≤
      (n:ℝ)*Zg*C*A*α^17*j^13*(ℓ/j)^34*(1+|log r|) := by
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul]
    calc _ = ((I.card:ℝ)*j)*((n:ℝ)*C*A*α^17*j^13*(ℓ/j)^34*(1+|log r|)) := by
              dsimp only [budget]
              ring
         _ ≤ Zg*((n:ℝ)*C*A*α^17*j^13*(ℓ/j)^34*(1+|log r|)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
         _ = _ := by ring
  refine ⟨fun ω ↦ ∑ u, single u ω,Finset.measurable_fun_sum _ (fun u _ ↦ hs u),?_,?_⟩
  · rw [lintegral_finset_sum _ (fun u _ ↦ hs u)]
    refine (sum_le_sum (fun u _ ↦ hh u)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) bot_le
  · intro θ hθ U hpU hZ' F P a ha S hPr hla hal hF hratio hflag f q hlead hq
      R' V' y N hR' hV' hN hy hfail x hx i hprep hheight
    let u : ↥I × Fin n := (⟨x,hx⟩,i)
    refine le_trans (b := single u (F,θ)) ?_ (Finset.single_le_sum (f := fun v ↦ single v (F,θ))
      (fun _ _ ↦ bot_le) (Finset.mem_univ u))
    obtain ⟨v,hv,ε,hε,Hv⟩ := hprep
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hΔlim.eventually_le_const hε] with m hm
    obtain ⟨z,hz,hvz⟩ := ellipticCenterGrid_covers (hΔ m) hv
    obtain ⟨hrow,hslope,hbad⟩ := Hv (Δ m) (hΔ m) hm ![z.1,z.2] hvz
    exact Hentry u.1 i m θ hθ U hpU hZ' S hPr hla hal hF hratio hflag hlead hq
      hR' hV' hN hy hfail z hz hrow hslope hbad hheight

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
