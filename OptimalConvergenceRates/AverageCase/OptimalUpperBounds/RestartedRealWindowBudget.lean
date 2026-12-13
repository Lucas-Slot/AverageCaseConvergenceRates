import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowBudget

/-! The measured window and physical height for a restarted real well.
The width of the fifth derivative uses the outer Taylor ratio, while the
shallow jets and the height use the fine ratio. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def restartedRealWindow (κ γ G C₀ X Xv D E T C B B₀ C₁ K₁ t M ℓ : ℝ) :
    RealWellMeasuredWindow :=
  let A := 2*8^6*E
  let r := 2*(8+Xv)
  let R := transverseWorkingRadius A (κ/4) r
  let Y := transverseWeightCost A (κ/4) r B
  let W₅ := (B+28^6*D*X)*C^2
  let χ := C₁*(W₅+1+(B+1)*(ℓ*C)^2+(24/t)^5*M*G^5*X+2*G)
  { flagBound := 4*C₀, retainedBound := K₁, fifthBound := B₀, hardBound := 1+8*C₀,
    fifthWidth := χ, derivativeBound := E+1, shallowBound := B+1, centerBound := Xv,
    heightBound := 2*Y, transverseRadius := R, thickness := T, separation := γ/8, scale := C }

theorem restartedRealWindow_positive {κ γ G C₀ X Xv D E T C B B₀ C₁ K₁ t M ℓ : ℝ}
    (hγ : 0 < γ) (hG : 0 ≤ G) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hXv : 0 ≤ Xv) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (hC : 0 < C) (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hC₁ : 0 < C₁)
    (hK₁ : 0 ≤ K₁) (ht : 0 < t) (hM : 0 ≤ M) :
    (restartedRealWindow κ γ G C₀ X Xv D E T C B B₀ C₁ K₁ t M ℓ).positive := by
  dsimp only [RealWellMeasuredWindow.positive,restartedRealWindow,transverseWeightCost]
  repeat' apply And.intro
  all_goals first | assumption | positivity

/-- A pointwise bound on a neighborhood of the true vertex persists on the dyadic
shell and acquires the physical amplitude and the two grid weights. -/
theorem RealWellMeasuredWindow.selected_disk_at_scale {h d : ℕ} (W : RealWellMeasuredWindow)
    (hd : 4 ≤ 2*d) (two : Bool) (denom : MvPolynomial (Fin (3+h)) ℝ)
    (δ e : ℝ) {r l a α j ℓ : ℝ} (hr : 0 < r) (hl : 0 < l) (ha : a ∈ Icc l (2*l))
    (hα : 0 < α) (hj : 0 < j) (hℓ : 0 < ℓ) (hW : W.positive)
    (obs : (Fin 2 → ℝ) → SignedJointOutput h hd) {z : Fin 2 → ℝ} (hz : ‖z‖+1 ≤ W.centerBound)
    (g : ℝ≥0∞) :
    let τ := W.scale*ℓ*r/(a*α*j^3)
    let Δ := W.fifthWidth*(r/(a*j))
    let flag := retainedFlagWindow h hd r l W.flagBound W.retainedBound
    (∃ d₀ > 0, ∀ {d : ℝ}, d ≤ d₀ → ∀ y ∈ closedBall z d,
      g ≤ mixedRealWellHeight hd two denom j e W.hardBound l W.fifthBound Δ (1/4) W.derivativeBound
        W.shallowBound W.centerBound W.heightBound W.transverseRadius τ (W.thickness*d) W.separation flag
        (signedMixedOutput h hd ℓ (y,obs y))) →
    let amp := δ^2/2*(α^2*r^4*ℓ^4)
    let ε (n : ℕ) := 1/((n : ℝ)+1)
    SelectedRealWindowDisk (closedBall 0 W.centerBound) ε
      (fun n y ↦ W.denominatorHeightAtScale hd two denom ℓ δ r l α j e (ε n) y (obs y))
      (ENNReal.ofReal (j⁻¹^2*amp)*g) := by
  intro τ Δ flag ⟨d₀,hd₀,H⟩ amp ε
  obtain ⟨_,_,_,_,hχ,_,hB,_,hK,_,hT,_⟩ := hW
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_min hd₀ zero_lt_one))] with n hn
  refine ⟨z,?_⟩
  intro y hy
  have hy' : y ∈ closedBall 0 W.centerBound := closedBall_subset_closedBall'
    (by rw [dist_zero_right]; linarith only [hz,hn.trans_le (min_le_right ..)]) hy
  refine ⟨hy',?_⟩
  have ht := H (hn.le.trans (min_le_left ..)) y hy
  have hdy := mixedRealWellHeight_dyadic hd two denom e W.hardBound W.fifthBound (1/4)
    W.derivativeBound W.centerBound W.transverseRadius (W.thickness*ε n) W.separation
    hr hl ha hα hj hℓ hT hχ.le hB hK flag (signedMixedOutput h hd ℓ (y,obs y))
  have hle := mul_le_mul_of_nonneg_left (ht.trans hdy) (bot_le : 0 ≤ ENNReal.ofReal (j⁻¹^2*amp))
  simpa only [RealWellMeasuredWindow.denominatorHeightAtScale,show (1/2 : ℝ)/2 = 1/4 by norm_num] using hle

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
