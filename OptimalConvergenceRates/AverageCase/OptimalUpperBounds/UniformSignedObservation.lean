import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawSignedObservation

/-! # Common observation cutoffs on separated signed shells

The two smallness conditions for the signed Gaussian density also put the entire
observation disk inside the common physical minimization window. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Restricting the inverse chart does not change the stationary profile or its observations. -/
def SampledPlanarResidual.restrictInverseRadius {h d : ℕ} {a δ c B R R' t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)}
    {F : Form ((3 + h) + 1) (2 * d)} {P : StoppingInput (3 + h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (hs : R' ≤ R) :
    SampledPlanarResidual F p U P a δ ha hδ c B R' t H J M Q V :=
  { S with
    inverse := fun z hz ↦
      let h := S.inverse z (ball_subset_ball hs hz)
      ⟨h.1, h.2.1, h.2.2.1, fun w hw ↦ h.2.2.2 w (closedBall_subset_closedBall hs hw)⟩
    inverse_flat := let ⟨C, hC, hI⟩ := S.inverse_flat
      ⟨C, hC, fun z hz ↦ hI z (ball_subset_ball hs hz)⟩
    inverse_analytic := S.inverse_analytic.mono (ball_subset_ball hs) }

/-- Both shell ratios control the minimization window at every point of the
observation disk. The cutoff is independent of the form, frame, and center. -/
theorem signed_observation_cutoff_conditions (h : ℕ) {J k t : ℝ} (hJ : 0 ≤ J)
    (hk : 0 < k) (hkt : k < t) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r l a j X : ℝ}, 0 < r → 0 < l → l ≤ a → 0 < j → ∀ e : ℝ,
      r/l ≤ η → r/(l*j)*(1+j+|e|)*(X+5) ≤ η → ∀ z : Fin 2 → ℝ, ‖z‖ ≤ X+5 →
      let w := (r/(a*j)) • signedFifthDirection j e z
      ‖w‖ ≤ k ∧ ‖w‖ < t ∧ J*(r/a+‖w‖)^2 ≤ k ∧
        16*((2*((1+h : ℕ) : ℝ)+1)*(J*(r/a+‖w‖)^2)^2) ≤ k^2 := by
  let D := 2 * ((1 + h : ℕ) : ℝ) + 1
  let b (u : ℝ) := J * (2 * u) ^ 2
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hb₀ : b 0 = 0 := by simp [b]
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), u < k ∧ b u < k ∧ 16 * (D * (b u) ^ 2) < k ^ 2 := by
    have hc : Continuous (fun u ↦ 16 * (D * (b u) ^ 2)) := by fun_prop
    exact (gt_mem_nhds hk).and ((hb.continuousAt.eventually_lt_const
      (hb₀.trans_lt hk)).and (hc.continuousAt.eventually_lt_const (by simpa [hb₀] using sq_pos_of_pos hk)))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hnear
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  have ⟨hηk, hbη, hsη⟩ := hε' (y := η) (by rw [Real.dist_0_eq_abs, abs_of_pos hη]; dsimp [η]; linarith)
  refine ⟨η, hη, ?_⟩
  intro r l a j X hr hl hla hj e hσ hscale z hz
  have ha := hl.trans_le hla
  let ρ := r / (a * j)
  let w := ρ • signedFifthDirection j e z
  have hρ : 0 < ρ := div_pos hr (mul_pos ha hj)
  have he : signedChartFrame hρ.ne' hj.ne' e z = w := by ext i; fin_cases i <;> rfl
  have hnorm := signedChartFrame_norm hρ hj e (realSlice z)
  rw [complexFrame_real, he, norm_realSlice_eq, norm_realSlice_eq] at hnorm
  have hs : r / a ≤ η := (div_le_div_of_nonneg_left hr.le hl hla).trans hσ
  have hw : ‖w‖ ≤ η := hnorm.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr.le (mul_pos hl hj)
      (mul_le_mul_of_nonneg_right hla hj.le)) (by positivity))
    hz (norm_nonneg _) (by positivity)).trans hscale)
  have hbd : J * (r / a + ‖w‖) ^ 2 ≤ b η := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hs, hw] : r / a + ‖w‖ ≤ 2 * η) 2) hJ
  refine ⟨hw.trans hηk.le, hw.trans_lt (hηk.trans hkt), hbd.trans hbη.le, ?_⟩
  apply le_trans _ hsη.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbd 2) (by positivity)) (by norm_num)

theorem signed_observation_at_cutoff (h : ℕ) {R t H J : ℝ} (hR : 0 < R)
    (hJ : 0 ≤ J) {k : ℝ} (hk : 0 < k) (hkR : 16 * k ≤ R) (hkt : k < t) (hkH : k < H / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d : ℕ} (hd : 4 ≤ 2 * d)
      {a δ c B M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {l j A L X : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L)
      (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2 * l) (hX : 0 ≤ X) (e : ℝ),
      P.r / l ≤ η → P.r / (l * j) * (1 + j + |e|) * (X + 5) ≤ η →
      ∀ x y : Fin 2 → ℝ, ‖x + L • y‖ ≤ X →
      rawSignedObservation hd p U F P.r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L
        (x + L • y) = S.signedWellObservation hd hj A e L x y := by
  obtain ⟨η,hη,H⟩ := signed_observation_cutoff_conditions h hJ hk hkt
  refine ⟨η,hη,?_⟩
  intro d hd a δ c B M Q V ha hδ p U F P S l j A L X hj hA hL hl hla hal hX e hσ hscale x y hxy
  apply S.rawSignedObservation_eq hd hj hA hL hl hla hal hk.le hkR hR hkH e x y
    (s := ball 0 (X+1)) isOpen_ball (mem_ball_zero_iff.mpr (by linarith only [hxy]))
  exact fun z hz ↦ H P.threshold_pos hl hla hj e hσ hscale z (by linarith only [mem_ball_zero_iff.mp hz])

theorem uniform_signed_observation (h : ℕ) {R t H J : ℝ} (hR : 0 < R)
    (ht : 0 < t) (hH : 0 < H) (hJ : 0 ≤ J) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ ∀ {d : ℕ} (hd : 4 ≤ 2 * d)
      {a δ c B M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {l j A L X : ℝ} (hj : 0 < j) (hA : 0 < A) (hL : 0 < L)
      (hl : 0 < l) (hla : l ≤ a) (hal : a ≤ 2 * l) (hX : 0 ≤ X) (e : ℝ),
      P.r / l ≤ η → P.r / (l * j) * (1 + j + |e|) * (X + 5) ≤ η →
      ∀ x y : Fin 2 → ℝ, ‖x + L • y‖ ≤ X →
      rawSignedObservation hd p U F P.r δ j A e (δ * l * R) (δ ^ 2 * l ^ 4 * k ^ 2 / 2) L
        (x + L • y) = S.signedWellObservation hd hj A e L x y := by
  let k := min (R / 16) (min (t / 2) (H / 4))
  have hk : 0 < k := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkR : 16 * k ≤ R := by linarith only [min_le_left (R / 16) (min (t / 2) (H / 4))]
  have hkt : k < t := lt_of_le_of_lt ((min_le_right ..).trans (min_le_left ..)) (by linarith only [ht])
  have hkH : k < H / 2 := lt_of_le_of_lt ((min_le_right ..).trans (min_le_right ..)) (by linarith only [hH])
  obtain ⟨η, hη, hh⟩ := signed_observation_at_cutoff h hR hJ hk hkR hkt hkH
  exact ⟨k, η, hk, hη, hh⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
