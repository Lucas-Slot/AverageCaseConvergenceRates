import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowRegime
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowLeading

/-! The sampled effective-depth alternative at the common center gives a physical
certificate whose height is bounded throughout each sufficiently small observation disk. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Plane := Fin 2 → ℝ

private theorem identity_micro_profile (f : Plane → ℝ) : microProfile f 0 1 = f := by
  funext y
  simp [microProfile]

set_option maxHeartbeats 1000000 in
/-- At the vertex constructed by `sampled_moving_real_vertex`, the weak fifth window
and the shallow rows follow from the effective depth alternative. The physical leading
coefficient determines the signed leading quartic at the origin and hence at the vertex. -/
theorem sampled_real_depth_shrinking_disk (h d : ℕ) (hd : 2 ≤ d)
    {R t J M V G Z C₀ c δ Q A₀ W κ γ η ζ X : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 1 ≤ G) (hZ : 0 ≤ Z)
    (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hA₀ : 0 < A₀) (hW : 0 ≤ W)
    (hκ : 0 < κ) (hγ : 0 < γ) (hη : 0 < η) (hη₁ : η ≤ 1) (hζ : 0 < ζ)
    (hX : 0 ≤ X) :
    ∃ (V₀ C ε ε₁ ε₂ K B₀ C₁ K₁ : ℝ) (u : ℕ),
      0 < V₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < K ∧ 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
    ∀ {l a B H : ℝ} {ha : 0 < a} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
      {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2 * l → a ≤ 1 →
      let σ := P.r / a
      σ ≤ 1 → σ ≤ t / 4 → J * σ ^ 2 ≤ min R (t / 8) / 4 →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2 * d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀ * jetWidth P.r a (slotKind k)) →
      ∀ {j A : ℝ} (hj : 0 < j) (hA : 0 < A) (b : ℝ), 1 + j + |b| ≤ G →
      Real.sqrt A * j ^ 2 ≤ A₀ →
      let ρ := P.r / (a * j)
      ρ ≤ 1 → ρ * G * X ≤ t / 2 →
      let τ := C * ρ / (Real.sqrt A * j ^ 2)
      τ ≤ ε → ∀ v : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile P.threshold_pos hj A b) v 0 →
      (∀ z : Plane, ‖z‖ ≤ 1 → |directionalCoeff v (realSlice z) 4| ≤ W) →
      let f := realChartValue (S.signedProfile P.threshold_pos hj A b)
      2 * ζ * A ≤ |(movingRealRows (realChartValue S.b) 0).2.2 0| →
      ∀ {two : Bool} {e : Fin 2 → Plane} {w D T₀ : ℝ} (hw : 0 < w) (hw₁ : w ≤ 1)
        (S₀ : MovingRealVertex f two e κ w X D T₀), S₀.regime hw₁ η γ ε₁ ε₂ →
      ∀ N : ℕ, let T := K * (N + 2 : ℝ) ^ u
        let ν := a ^ 4 / (A * P.r ^ 4)
        let k := 2 / (δ ^ 2 * a ^ 4)
        let RR := transverseWorkingRadius (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X))
        let Y := transverseWeightCost (2 * 8 ^ 6 * V₀) (κ / 4) (2 * (G * Q + X)) T
        let F₅ := (T + 28 ^ 6 * V₀ * X) * C ^ 2
        let Δ := C₁ * ((F₅ + 1 + (T + 1) * C ^ 2 + (24 / t) ^ 5 * M * G ^ 5 * X + 2 * G) * ρ)
        let E := retainedFlagWindow h (by omega : 4 ≤ 2 * d) P.r l (4 * C₀) K₁
        chartCertificate P.f (pathRadiusFraction c (3 + h) * P.r) (k⁻¹ * (ν⁻¹ * (T * (3/4) ^ (N+3))))
          (max (2 * B) (k⁻¹ * max (max V₀ (ν⁻¹ * (T * (384 * 9 ^ (N+4))))) (2 * H ^ 2)))
          (8 * (N+5) + 1 + 2 * (1+h)^2 + ((3+h)-2)) ∨
        ∃ i : Fin 2, let axis := movingRealAxis f (e i) κ w S₀.point
          let m := measuredTransverseMinimum axis (movingRealRows f S₀.point) RR
          let g := Y * τ ^ 3 / max τ |m|
          chartCertificate P.f (pathRadiusFraction c (3 + h) * P.r) (k⁻¹ * (ν⁻¹ * g))
            (max (2 * B) (k⁻¹ * max (ν⁻¹ * Y) (2 * H ^ 2)))
            (15 + 2 * (1+h)^2 + ((3+h)-2)) ∧
          ∃ r > 0, ∀ {d₀ : ℝ}, d₀ ≤ r → ∀ y ∈ closedBall S₀.point d₀,
            ENNReal.ofReal g ≤ mixedRealWellHeight (by omega) two (rationalDenominator d p U)
              j b (1 + 8 * C₀) l B₀ Δ (ζ / 2) (max D V₀ + 1) (T + 1) X (2 * Y)
              RR τ (T₀ * d₀) (γ / 8) E
              (signedMixedOutput h (by omega) 1 (y, S.signedWellObservation (by omega) hj A b 1 0 y)) := by
  obtain ⟨V₀, C, ε, ε₁, ε₂, K, u, hV₀, hC, hε, hε₁, hε₂, hK, hdepth⟩ :=
    sampled_real_well_depths_with_leading hM ht hQ hG hA₀ hW hκ hγ hη hη₁ hX
  obtain ⟨B₀, C₁, K₁, hB₀, hC₁, hK₁, hwindow⟩ := sampled_real_window_shrinking_disk
    (c := c) h d hd hR ht hJ hM hV (zero_le_one.trans hG) hZ hC₀ hδ
  let ε' := min ε (ζ / (V₀ * (X + 1)))
  have hpos : 0 < V₀ * (X + 1) := by positivity
  refine ⟨V₀, C, ε', ε₁, ε₂, K, B₀, C₁, K₁, u, hV₀, hC, lt_min hε (div_pos hζ hpos),
    hε₁, hε₂, hK, hB₀, hC₁, hK₁, ?_⟩
  intro l a B H ha p U F P S hF hp hl hla hal ha₁ σ hσ hσt hsep hbox j A hj hA b hG' hA'
    ρ hρ₁ hρX τ hτε v hv hfour f hlead two e w D T₀ hw hw₁ S₀ hreg N T ν k RR Y F₅ Δ E
  have hlead' : 2 * ζ ≤ |(movingRealRows f 0).2.2 0| := by
    change 2 * ζ ≤ |(movingRealRows (realChartValue (S.signedProfile P.threshold_pos hj A b)) 0).2.2 0|
    rw [S.signed_leading_quartic P.threshold_pos hj hA b, abs_div, abs_of_pos hA]
    exact (le_div_iff₀ hA).mpr hlead
  have hτ : 0 < τ := div_pos (mul_pos hC (div_pos P.threshold_pos (mul_pos ha hj)))
    (mul_pos (Real.sqrt_pos.mpr hA) (sq_pos_of_pos hj))
  have hτeq : C * (P.r / a) / (Real.sqrt A * j ^ 3) = τ := by
    dsimp only [τ, ρ]
    field_simp
    <;> ring
  have hτε₀ := hτeq.symm ▸ hτε.trans (min_le_left .. : ε' ≤ ε)
  have hx : ‖S₀.point‖ < X := by linarith only [S₀.inside]
  have Hdep := hdepth S P.threshold_pos hj hA b rfl hG' hA' hτε₀ v hv hfour hx.le
    (S₀.direction hw₁) (S₀.regime_depth hreg) N
  dsimp only at Hdep
  rw [hτeq] at Hdep
  rcases Hdep with hcert | ⟨hdrift, _, _, i, _, _, hrows, _, hfifth, hcert⟩
  · exact Or.inl hcert
  · refine Or.inr ⟨i, hcert, ?_⟩
    have hT : 0 ≤ T := by dsimp only [T]; positivity
    have hY : 0 ≤ Y := by dsimp only [Y, transverseWeightCost]; positivity
    let x := S₀.point
    let q := movingRealRows f
    have hd' : |(q x).2.2 0 - (q 0).2.2 0| ≤ V₀ * τ * X := hdrift
    have hcut := (le_div_iff₀ hpos).mp (hτε.trans (min_le_right .. : ε' ≤ ζ / (V₀ * (X + 1))))
    have hle : V₀ * τ * X ≤ ζ := by nlinarith only [hcut, mul_nonneg hV₀.le hτ.le]
    have hlow : ζ ≤ |(q x).2.2 0| := by
      change 2 * ζ ≤ |(q 0).2.2 0| at hlead'
      have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans (hd'.trans hle)
      linarith only [hlead', (abs_le.mp hh).1]
    have HH := hwindow S hF hp hl hla hal ha₁ hσ hσt hsep hbox hj hA
      (show (0 : ℝ) < 1 by norm_num) b two 0 x (e i) (e (Fin.rev i)) X (max D V₀) T F₅
      C ζ X Y RR T₀ (γ / 8) κ w hG' hT hY hC hζ (by simpa only [one_smul, zero_add] using hx)
      hρ₁ hρX
    simp only [identity_micro_profile] at HH
    apply HH hκ hw hw₁ hx (S₀.unit i) (S₀.unit _) S₀.analytic
      (fun z hz ↦ (S₀.third z hz).trans (le_max_left ..)) (S₀.charts i)
      (fun _ ↦ S₀.charts _) _ (S₀.regime_separation hγ hreg i) hlow
      (hrows.toShallowOutputWindows.mono_derivative (le_max_right ..)) hfifth
    intro d₀ hd₀ y hy
    obtain ⟨hy', hyrows⟩ := S₀.near hd₀ y hy
    exact ⟨hy', hyrows i⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
