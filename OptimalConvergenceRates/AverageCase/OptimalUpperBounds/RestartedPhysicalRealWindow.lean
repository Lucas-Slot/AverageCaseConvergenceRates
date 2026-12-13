import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingRealWindowSample
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealWellBounds

/-! A shallow real direction at a restarted vertex imposes the physical weak fifth
window on the original sampled form. Thickening the vertex gives the measured
reciprocal-height bound in the original Gaussian coordinates. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_restarted_fifth_tolerance {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ)
    (T : TaylorParent 2) (hT : T.f = S.signedProfile hr hj A e) (x y u : Fin 2 → ℝ)
    {ℓ X W D C : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hu : u 0^2+u 1^2 = 1)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hD : 0 ≤ D) (hL : X ≤ (T.L : ℝ)/2) (hx : ‖x+ℓ • y‖ ≤ X) :
    let τ := C*(r/a)/(Real.sqrt A*j^3)
    T.K/(T.L : ℝ)^2 ≤ D*τ^2 →
    |unitWellCoeff (microProfile (realChartValue (S.signedProfile hr hj A e)) x ℓ) y u 0 5| ≤ W*(ℓ*τ)^2 →
    |unitWellCoeff (realChartValue S.b) 0 (signedFifthDirection j e u) 0 5| ≤
      (W+28^6*D*X)*C^2*(r/(a*j)) := by
  intro τ htail h₅
  have H := sampled_micro_fifth_at_parent S hr hj hA e T hT x y u hℓ hu hX hL hx htail h₅
  have hscale : W*(ℓ*τ)^2/ℓ ≤ W*τ^2 := by
    calc _ = (W*τ^2)*ℓ := by field_simp
         _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hW (sq_nonneg _)) hℓ₁
  apply H.trans
  calc _ ≤ (W*τ^2+28^6*(D*τ^2)*X)*(a*A*j^5)/r := by gcongr
       _ = _ := by dsimp only [τ]; field_simp; rw [Real.sq_sqrt hA.le]; ring

theorem sampled_restarted_real_window (h d : ℕ) (hd : 2 ≤ d) {R t J M V G Z C₀ c δ : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hV : 0 ≤ V) (hG : 0 ≤ G)
    (hZ : 0 ≤ Z) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ B₀ C₁ K₁ : ℝ, 0 < B₀ ∧ 0 < C₁ ∧ 0 < K₁ ∧
    ∀ {l a B H Q : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
      ‖F‖ ≤ Z → ‖frameParameters p U‖ ≤ Z → 0 < l → l ≤ a → a ≤ 2*l → a ≤ 1 →
      let σ := P.r/a
      σ ≤ 1 → σ ≤ t/4 → J*σ^2 ≤ min R (t/8)/4 →
      (∀ k : DerivativeSlot h, |projectiveTaylorBlock (by omega : 3 ≤ 2*d) p U F
        (derivativeSlotEmbedding (by omega) k)| ≤ C₀*jetWidth P.r a (slotKind k)) →
      ∀ {j A ℓ : ℝ} (hj : 0 < j) (hA : 0 < A) (hℓ : 0 < ℓ) (b : ℝ)
        (P₀ : TaylorParent 2) (x : Fin 2 → ℝ) (X D C : ℝ),
      P₀.f = S.signedProfile P.threshold_pos hj A b → 1+j+|b| ≤ G → ℓ ≤ 1 →
      0 ≤ X → 0 ≤ D → 0 < C → X ≤ (P₀.L : ℝ)/2 →
      let ρ := P.r/(a*j)
      let τ := C*(P.r/a)/(Real.sqrt A*j^3)
      let s := ℓ*τ
      ρ ≤ 1 → ρ*G*X ≤ t/2 → P₀.K/(P₀.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue (S.signedProfile P.threshold_pos hj A b)) x ℓ
      ∀ {κ w Xv E T γ Y RR W : ℝ} {two : Bool} {e : Fin 2 → Fin 2 → ℝ}
        (v : MovingRealVertex f two e κ w Xv E T) (i : Fin 2),
      let u := movingRealAxis f (e i) κ w v.point
      let q := movingRealRows f v.point
      let Δ := C₁*((((W+28^6*D*X)*C^2+1+(W+1)*(ℓ*C)^2+(24/t)^5*M*G^5*X+2*G))*ρ)
      let flag := retainedFlagWindow h (by omega : 4 ≤ 2*d) P.r l (4*C₀) K₁
      0 < κ → 0 < w → w ≤ 1 → 0 ≤ W → 0 ≤ Y → ‖x+ℓ • v.point‖ < X →
      (two = true → γ < |vertexDet u (movingRealAxis f (e (Fin.rev i)) κ w v.point)|) →
      1/2 ≤ |q.2.2 0| → ShallowMeasuredRows q (slopeCoefficients f v.point) u E W s →
      |unitWellCoeff f v.point u 0 5| ≤ W*s^2 →
      ∃ r > 0, ∀ {d₀ : ℝ}, d₀ ≤ r → ∀ y ∈ closedBall v.point d₀,
        ENNReal.ofReal (Y*s^3/max s |measuredTransverseMinimum u q RR|) ≤
          mixedRealWellHeight (by omega) two (rationalDenominator d p U) j b (1+8*C₀) l B₀
            Δ (1/4) (E+1) (W+1) Xv (2*Y) RR s (T*d₀) γ flag
            (signedMixedOutput h (by omega) ℓ (y,S.signedWellObservation (by omega) hj A b ℓ x y)) := by
  obtain ⟨B₀,C₁,K₁,hB₀,hC₁,hK₁,Hwin⟩ :=
    sampled_real_window_shrinking_disk (c := c) h d hd hR ht hJ hM hV hG hZ hC₀ hδ
  refine ⟨B₀,C₁,K₁,hB₀,hC₁,hK₁,?_⟩
  intro l a B H Q ha p U F P S hF hp hl hla hal ha₁ σ hσ hσt hsep hbox j A ℓ hj hA hℓ b
    P₀ x X D C hP he hℓ₁ hX hD hC hL ρ τ s hρ hρX htail f κ w Xv E T γ Y RR W two e v i
    u q Δ flag hκ hw hw₁ hW hY hxy hdet hlead hrows hfifth
  let W₅ := (W+28^6*D*X)*C^2
  have hphysical := sampled_restarted_fifth_tolerance S P.threshold_pos hj hA b P₀ hP x
    v.point u hℓ hℓ₁ (wellAxis_unit (v.unit i) _) hX hW hD hL hxy.le htail hfifth
  have hs : ℓ*C*ρ/(Real.sqrt A*j^2) = s := by dsimp only [s,τ,ρ]; ring
  have h := Hwin S hF hp hl hla hal ha₁ hσ hσt hsep hbox hj hA hℓ b two x v.point
    (e i) (e (Fin.rev i)) X E W W₅ (ℓ*C) (1/2) Xv Y RR T γ κ w he hW hY (mul_pos hℓ hC)
    (by norm_num) hxy hρ hρX
  dsimp only at h
  change ℓ*C*(P.r/(a*j))/(Real.sqrt A*j^2) = s at hs
  rw [hs] at h
  have hz : ‖v.point‖ < Xv := by linarith only [v.inside]
  have result := h hκ hw hw₁ hz (v.unit i) (v.unit _) v.analytic v.third (v.charts i)
    (fun _ ↦ v.charts _) (fun hd y hy ↦ ⟨(v.near hd y hy).1,(v.near hd y hy).2 i⟩)
    hdet hlead hrows.toShallowOutputWindows hphysical
  simpa only [show (1/2 : ℝ)/2 = 1/4 by norm_num] using result

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
