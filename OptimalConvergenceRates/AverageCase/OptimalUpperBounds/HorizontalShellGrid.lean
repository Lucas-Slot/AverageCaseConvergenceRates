import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MicroTaylorCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives

/-! # The fixed horizontal grid for a restarted signed chart

At a horizontal cluster of width `j`, jets of order `k ≤ 3` have size `O(j^(4-k))`.
A bounded fourth derivative propagates these bounds to a fixed horizontal mesh. After
rescaling by `L ≥ j` all the low jets stay bounded on a fixed micro-disk. -/

noncomputable section

open Set Metric
open scoped ContDiff
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Mesh of step `j` in the bounded horizontal interval, measured from its left endpoint. -/
def horizontalShellGrid (P j : ℝ) : Finset ℝ :=
  (Finset.range (⌊2 * P / j⌋₊ + 1)).image (fun i : ℕ ↦ -P + i * j)

theorem horizontalShellGrid_card {P j : ℝ} (hP : 0 ≤ P) (hj : 0 < j) :
    ((horizontalShellGrid P j).card : ℝ) * j ≤ 2 * P + j := by
  have hc : (horizontalShellGrid P j).card ≤ ⌊2 * P / j⌋₊ + 1 :=
    (Finset.card_image_le).trans (Finset.card_range _).le
  have hf := (le_div_iff₀ hj).mp (Nat.floor_le (by positivity : 0 ≤ 2 * P / j))
  calc _ ≤ ((⌊2 * P / j⌋₊ + 1 : ℕ) : ℝ) * j :=
         mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj.le
       _ ≤ _ := by push_cast; linarith

theorem horizontalShellGrid_covers {P j s : ℝ} (hj : 0 < j) (hs : |s| ≤ P) :
    ∃ g ∈ horizontalShellGrid P j, |g| ≤ P ∧ |s - g| ≤ j := by
  let k := ⌊(s + P) / j⌋₊
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  have hs₀ : 0 ≤ (s + P) / j := div_nonneg (by linarith) hj.le
  have hl' := (le_div_iff₀ hj).mp (Nat.floor_le hs₀)
  have hr' := (div_lt_iff₀ hj).mp (Nat.lt_floor_add_one ((s + P) / j))
  change (k : ℝ) * j ≤ s + P at hl'
  change s + P < ((k : ℝ) + 1) * j at hr'
  have hk : k ≤ ⌊2 * P / j⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hj.le)
  refine ⟨-P + k * j, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩,
    abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hj.le], by linarith⟩, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem restart_jet_transport {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {w K : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hf : ∀ z ∈ closedBall x w, AnalyticAt ℝ f z)
    (h₄ : ∀ z ∈ closedBall x w, ‖iteratedFDeriv ℝ 4 f z‖ ≤ K)
    (h₀ : ∀ k < 4, ‖iteratedFDeriv ℝ k f x‖ ≤ K * w ^ (4 - k)) :
    ∀ n k : ℕ, k + n = 4 → ∀ y ∈ closedBall x w,
      ‖iteratedFDeriv ℝ k f y‖ ≤ ((n : ℝ) + 1) * K * w ^ n := by
  intro n
  induction n with
  | zero =>
    intro k hk y hy
    obtain rfl : k = 4 := by omega
    simpa using h₄ y hy
  | succ n ih =>
    intro k hk y hy
    have hnext (z) (hz : z ∈ closedBall x w) := ih (k + 1) (by omega) z hz
    have hv := (convex_closedBall x w).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hf z hz).contDiffAt.differentiableAt_iteratedFDeriv
        (by simp : (k : WithTop ℕ∞) < ω))
      (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hnext z hz)
      (mem_closedBall_self hw) hy
    have hy' : ‖y - x‖ ≤ w := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have hlow := h₀ k (by omega)
    rw [show 4 - k = n + 1 by omega] at hlow
    let T := iteratedFDeriv ℝ k f
    calc ‖T y‖ = ‖(T y - T x) + T x‖ := by rw [sub_add_cancel]
         _ ≤ ‖T y - T x‖ + ‖T x‖ := norm_add_le ..
         _ ≤ (((n : ℝ) + 1) * K * w ^ n) * w + K * w ^ (n + 1) :=
           add_le_add (hv.trans (mul_le_mul_of_nonneg_left hy' (by positivity))) hlow
         _ = _ := by push_cast; ring

private theorem micro_jet_norm (f : (Fin 2 → ℝ) → ℝ) (x y : Fin 2 → ℝ) {L : ℝ}
    (hL : 0 < L) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (microProfile f x L) y‖ =
      (L ^ 4)⁻¹ * L ^ k * ‖iteratedFDeriv ℝ k f (x + L • y)‖ := by
  have he : iteratedFDeriv ℝ k (microProfile f x L) y =
      ((L ^ 4)⁻¹ * L ^ k) • iteratedFDeriv ℝ k f (x + L • y) := by
    ext1 v
    exact micro_iterated_derivative f x y hL k v
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Propagate the horizontal inflection-point jets and rescale at a fixed grid point.
The fifth derivative picks up exactly one power of the restart length. -/
theorem horizontal_grid_restart {f : (Fin 2 → ℝ) → ℝ} {P j L N K β s : ℝ}
    (hj : 0 < j) (hjL : j ≤ L) (hN : 0 ≤ N) (hK : 0 ≤ K) (hs : |s| ≤ P)
    (hf : ∀ z ∈ closedBall (Pi.single (0 : Fin 2) s) ((1 + N) * L), AnalyticAt ℝ f z)
    (h₄ : ∀ z ∈ closedBall (Pi.single (0 : Fin 2) s) ((1 + N) * L),
      ‖iteratedFDeriv ℝ 4 f z‖ ≤ K)
    (h₅ : ∀ z ∈ closedBall (Pi.single (0 : Fin 2) s) ((1 + N) * L),
      ‖iteratedFDeriv ℝ 5 f z‖ ≤ β)
    (hlow : ∀ k < 4, ‖iteratedFDeriv ℝ k f (Pi.single 0 s)‖ ≤ K * j ^ (4 - k)) :
    ∃ g ∈ horizontalShellGrid P j, |g| ≤ P ∧ |s - g| ≤ j ∧
      ∀ y : Fin 2 → ℝ, ‖y‖ ≤ N →
        let G := microProfile f (Pi.single 0 g) L
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k G y‖ ≤ 5 * K * (1 + N) ^ 4) ∧
        ‖iteratedFDeriv ℝ 5 G y‖ ≤ L * β := by
  obtain ⟨g, hg, hgP, hsg⟩ := horizontalShellGrid_covers hj hs
  refine ⟨g, hg, hgP, hsg, ?_⟩
  intro y hy G
  let x : Fin 2 → ℝ := Pi.single 0 s
  let z : Fin 2 → ℝ := Pi.single 0 g + L • y
  let w := (1 + N) * L
  have hL := hj.trans_le hjL
  have hw : L ≤ w := by dsimp [w]; nlinarith only [mul_nonneg hN hL.le]
  have hgap : ‖(Pi.single (0 : Fin 2) g : Fin 2 → ℝ) - x‖ ≤ j := by
    rw [show (Pi.single 0 g : Fin 2 → ℝ) - x = Pi.single 0 (g - s) by
      ext i; by_cases hi : i = 0 <;> simp [x, hi]]
    rw [Pi.norm_single, Real.norm_eq_abs, abs_sub_comm]
    exact hsg
  have hz : z ∈ closedBall x w := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have he : z - x = ((Pi.single (0 : Fin 2) g : Fin 2 → ℝ) - x) + L • y := by dsimp [z]; abel
    rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    exact (add_le_add (hgap.trans hjL) (mul_le_mul_of_nonneg_left hy hL.le)).trans_eq
      (by dsimp [w]; ring)
  have h₀ (k : ℕ) (hk : k < 4) := (hlow k hk).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hj.le (hjL.trans hw) (4 - k)) hK)
  constructor
  · intro k hk
    have he := restart_jet_transport (hL.le.trans hw) hK hf h₄ h₀ (4 - k) k (by omega) z hz
    have hsum : k + (4 - k) = 4 := by omega
    rw [micro_jet_norm _ _ _ hL k]
    apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
    calc _ = (((4 - k : ℕ) : ℝ) + 1) * K * (1 + N) ^ (4 - k) := by
           dsimp only [w]
           rw [mul_pow]
           have hp := congrArg (fun m : ℕ ↦ L ^ m) hsum
           rw [pow_add] at hp
           calc _ = ((((4 - k : ℕ) : ℝ) + 1) * K * (1 + N) ^ (4 - k)) *
                   ((L ^ 4)⁻¹ * (L ^ k * L ^ (4 - k))) := by ring
                _ = _ := by rw [hp, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), mul_one]
         _ ≤ 5 * K * (1 + N) ^ 4 := by
           gcongr
           · have hn : ((4 - k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show 4 - k ≤ 4 by omega)
             linarith
           · linarith
           · omega
  · rw [micro_jet_norm _ _ _ hL 5]
    have hscale : (L ^ 4)⁻¹ * L ^ 5 = L := by field_simp
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (h₅ z hz) hL.le

/-- For an actual sampled signed residual, a cluster with small jets at its horizontal
inflection restarts at a fixed mesh point. The fifth-order ratio changes from `τ` to `L * τ`
uniformly on the entire micro-disk. The alternative gives squares on the original cap. -/
theorem sampled_horizontal_grid_restart {M t Q G Z W N P₀ D : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hN : 0 ≤ N) (hP : 0 ≤ P₀) :
    ∃ B₀ C K ε : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < K ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (_hA : 0 < A) (e : ℝ),
      P.r = r → 1 + j + |e| ≤ G → Real.sqrt A * j ^ 2 ≤ Z →
      let τ := C * (r / a) / (Real.sqrt A * j ^ 3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
      (∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3 + h) * r) 0
        (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max (M * B₀) (2 * H ^ 2)))
        (k + 2 * (1 + h) ^ 2 + ((3 + h) - 2))) ∨
      let f := realChartValue (S.signedProfile hr hj A e)
      ∀ {s L : ℝ}, j ≤ L → L ≤ 1 → |s| ≤ P₀ →
      (∀ k < 4, ‖iteratedFDeriv ℝ k f (Pi.single 0 s)‖ ≤ D * j ^ (4 - k)) →
      ∃ g ∈ horizontalShellGrid P₀ j, |g| ≤ P₀ ∧ |s - g| ≤ j ∧
        ∀ y : Fin 2 → ℝ, ‖y‖ ≤ N →
          (∀ k ≤ 4, ‖iteratedFDeriv ℝ k (microProfile f (Pi.single 0 g) L) y‖ ≤ K) ∧
          ‖iteratedFDeriv ℝ 5 (microProfile f (Pi.single 0 g) L) y‖ ≤ K * (L * τ) := by
  obtain ⟨B₀, C, B₁, hB₀, hC, _, hder⟩ := signed_well_derivatives hM ht hQ hG hZ hW
  obtain ⟨M₁, K₁, ε, hM₁, hK₁, hε, hdisk⟩ := hder (P₀ := P₀ + (1 + N)) (by positivity)
  let D₀ := max M₁ D
  let K := max (5 * D₀ * (1 + N) ^ 4) K₁
  refine ⟨B₀, C, K, ε, hB₀, hC, hK₁.trans_le (le_max_right ..), hε, ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA e hPr hG' hZ' τ hτε q hq hfour
  obtain ⟨_, _, hAn, hlow, hhigh⟩ | hsq := hdisk S hr hj hA e hPr hG' hZ' hτε q hq hfour
  · right
    intro f s L hL hL₁ hs hsmall
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hL₀ := hj.trans_le hL
    have hD₀ : 0 ≤ D₀ := hM₁.le.trans (le_max_left ..)
    have hsub : closedBall (Pi.single (0 : Fin 2) s) ((1 + N) * L) ⊆
        closedBall (0 : Fin 2 → ℝ) (P₀ + (1 + N)) := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right, Pi.norm_single, Real.norm_eq_abs]
      linarith only [hs, mul_le_of_le_one_right (by positivity : 0 ≤ 1 + N) hL₁]
    obtain ⟨g, hg, hgP, hsg, hbound⟩ := horizontal_grid_restart hj hL hN hD₀ hs
      (fun z hz ↦ hAn z (hsub hz))
      (fun z hz ↦ (hlow 4 le_rfl z (hsub hz)).trans (le_max_left ..))
      (fun z hz ↦ hhigh z (hsub hz))
      (fun k hk ↦ (hsmall k hk).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (pow_nonneg hj.le _)))
    refine ⟨g, hg, hgP, hsg, ?_⟩
    intro y hy
    obtain ⟨h₀, h₅⟩ := hbound y hy
    refine ⟨fun k hk ↦ (h₀ k hk).trans (le_max_left ..), ?_⟩
    exact h₅.trans ((mul_left_comm L K₁ τ).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hL₀.le hτ.le)))
  · exact Or.inl hsq

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
