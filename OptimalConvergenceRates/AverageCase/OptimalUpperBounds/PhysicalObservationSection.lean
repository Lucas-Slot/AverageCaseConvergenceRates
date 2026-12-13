import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConstantComparisonInput
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedPlanarSection
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltInverseOrder

/-! # Constructing a comparison section on a physical observation domain

The Gaussian comparison needs an analytic section for each coefficient vector in
the integration domain. Bounds on its physical objective and the first two hard
derivatives suffice. All radii are chosen before the form and hard matrix. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder
open OptimalConvergenceRates.QuarticConvergence OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_observation_section (h : ℕ) {K S₀ M : ℝ} (hK : 0 ≤ K) (hS : 0 < S₀)
    (hM : 0 ≤ M) :
    ∃ R t H J η : ℝ, 0 < R ∧ 0 < t ∧ 0 < H ∧ 0 ≤ J ∧ 0 < η ∧
    ∀ {d : ℕ} (hd : 2 ≤ d) {r a δ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2)
      (ha : 0 < a) (hδ : 0 < δ) (c B Q V : ℝ) (hQ : 0 ≤ Q)
      (p : Fin (3 + h) → ℝ) (U : ChartFrame (3 + h)) (F : Form ((3 + h) + 1) (2 * d))
      (N : (HardFlagAxis h → ℝ) ≃ₗ[ℝ] (HardFlagAxis h → ℝ))
      (f : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ) → ℂ),
      let σ := r / a
      let m := 2 / (δ ^ 2 * a ^ 4)
      let E := coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' N)
      σ ≤ η →
      (∀ w, ‖N w‖ ≤ 4 * (max 1 (Real.sqrt ((3 / 4 : ℝ) * c))⁻¹) * a * ‖w‖) →
      (∀ i j, |(E.trans U) (Pi.single j 1) i| ≤ K) →
      (∀ v w, f (realSlice v, realSlice w) = ((m * (affineProjectiveValue F
        (p + U (physicalBlockPoint ha.ne' hδ.ne' N v w)) - spherePolyMin F.toMvPolynomial) : ℝ) : ℂ)) →
      AnalyticOnNhd ℂ f (ball 0 S₀) → (∀ z ∈ ball 0 S₀, ‖f z‖ ≤ M) →
      ‖fiberGradient f 0‖ ≤ M * σ ^ 2 →
      ‖fiberHessian f 0 - diagonalHessian (1 + h) 2‖ ≤ min (M * σ) (1 / 8) →
      (∀ u : Fin 2 → ℂ, ‖hardGradientEval _ (1 + h) (fderiv ℂ (fderiv ℂ f) 0 (u, 0))‖ ≤
        M * σ * ‖u‖) →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 8 * σ → (f (realSlice v, 0)).re ≤ V * σ ^ 4) →
      ∃ P : StoppingInput (3 + h), P.r = r ∧
        Nonempty (SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) := by
  obtain ⟨R, C, hR, hC, hi⟩ := exact_soft_chart_inverse_order_five_unique (3 + h) hK
  obtain ⟨t₀, H, J, ht₀, hH, _, hJ, hstat⟩ := projective_stationary_section
    (h := h) hR hS hC hM hM
  let t := min t₀ S₀
  let η := min R t / 2
  have ht : 0 < t := lt_min ht₀ hS
  have hη : 0 < η := half_pos (lt_min hR ht)
  refine ⟨R, t, H, J, η, hR, ht, hH, hJ, hη, ?_⟩
  intro d hd r a δ hr hr₁ ha hδ c B Q V hQ p U F N f σ m E hσ hN hE hf hfa hbound hgrad hess hmix hsoft
  have hm : 0 < m := by dsimp [m]; positivity
  have hσ₀ : 0 < σ := div_pos hr ha
  have hσR : σ < R := hσ.trans_lt ((half_lt_self (lt_min hR ht)).trans_le (min_le_left ..))
  have hσt : σ < t := hσ.trans_lt ((half_lt_self (lt_min hR ht)).trans_le (min_le_right ..))
  let slots := univ.map (softFlagEmbedding h)
  obtain ⟨I, hI⟩ := hi d hd slots p (E.trans U) hE
  have hsec := hstat hσ₀.le (hσt.le.trans (min_le_left ..)) hm.le F p U E I f hf
    (fun z hz ↦ (hI z hz).2.2.2.1) (fun z hz ↦ ⟨(hI z hz).1, (hI z hz).2.1⟩)
    (fun z hz ↦ (hI z hz).2.2.2.2.2.1) hfa hbound hgrad (hess.trans (min_le_left ..)) hmix
  let e := packFlagProduct h
  let g (z) := f (e.symm (I (e z)))
  obtain ⟨G, hG, hrG, hba, hbb, hbr, hmin, _⟩ :=
    (hsec.mono_radius (show t ≤ t₀ from min_le_left ..)).residual_trace
  let b (z) := g (z, G z)
  have hn := (hbr 0 (by simpa using ht)).1
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  change 0 ≤ b (realSlice 0) at hn
  rw [hz] at hn
  let P := constantStoppingInput (3 + h) hr hr₁ ((m⁻¹ : ℝ) * b 0)
    (mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hm.le)) hn)
  refine ⟨P, rfl, ⟨⟨N, hN, I, f, b, G, hf, ?_, ?_, hfa 0 (mem_ball_self hS),
    hess.trans ((min_le_right ..).trans (by norm_num)), ?_, fun _ ↦ rfl,
    fun z hz ↦ (hG z hz).1, fun z hz ↦ (hG z hz).2.2.1, fun z hz ↦ (hG z hz).2.2.2,
    fun z hz ↦ (hI z hz).2.2.2.1, hrG, hba, hbb, fun z hz ↦ (hbr z hz).1, ?_, hsoft, ?_, ?_⟩⟩⟩
  · intro z hz
    exact ⟨(hI z hz).1, (hI z hz).2.2.1, (hI z hz).2.2.2.2.2⟩
  · exact ⟨C, hC, fun z hz ↦ (hI z hz).2.1⟩
  · have hs : ball (0 : (Fin 2 → ℂ) × (Fin (1 + h) → ℂ)) t ⊆ ball 0 S₀ :=
      ball_subset_ball (min_le_right ..)
    exact ⟨hfa.mono hs, fun z hz ↦ hbound z (hs hz), hgrad, hess, hmix⟩
  · intro z hz w hw
    simpa only [flagPullback, packFlagReal, ← packFlagProduct_real] using hmin z hz w hw
  · exact stationary_soft_disk_value hσR I (fun z hz ↦ (hI z hz).1)
      (fun z hz ↦ (hI z hz).2.2.2.2.2.1) (fun z hz ↦ (hI z hz).2.2.2.2.1) f b
      (fun z hz ↦ (hbr z (hz.trans_lt hσt)).2) hsoft
  · intro k ν A hk
    have hpos : 0 ≤ m⁻¹ * max A (2 * H ^ 2) := mul_nonneg (inv_nonneg.mpr hm.le)
      ((by positivity : 0 ≤ 2 * H ^ 2).trans (le_max_right ..))
    have hh := hk.constant_value (k := 3 + h) (mul_nonneg hQ hσ₀.le) (inv_nonneg.mpr hm.le)
      ((mul_le_mul_of_nonneg_left (le_max_left A (2 * H ^ 2)) (inv_nonneg.mpr hm.le)).trans
        (le_max_right (2 * B) _)) (hpos.trans (le_max_right ..))
      (s := pathRadiusFraction c (3 + h) * r) (2 * (1 + h) ^ 2 + ((3 + h) - 2))
    simpa only [P, constantStoppingInput, m, Complex.ofReal_inv, Nat.add_assoc] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
