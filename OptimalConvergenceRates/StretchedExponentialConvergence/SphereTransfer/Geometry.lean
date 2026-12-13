import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.GeometryInvariant
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Bounds

/-!
# Local minima of the radial extension

Every constrained cube local minimum is an interior point with squared radius in `[1/2,1]`.
Its direction is a constrained local minimum of the original sphere objective.
-/

noncomputable section

open MvPolynomial Finset Set Filter
open scoped BigOperators Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds QuarticConvergence SphereBallTransfers

theorem abs_coordinate_le_one_of_mem_sphereSet {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ sphereSet n) (i : Fin n) : |u i| ≤ 1 := by
  have hsum : ∑ j, u j ^ 2 = 1 := by simpa [sphereSet, sphereQuadratic] using hu
  have hi : u i ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
  nlinarith [sq_abs (u i), abs_nonneg (u i)]

theorem radial_mem_scaledHypercube {n : ℕ} {u : Fin n → ℝ}
    (hu : u ∈ sphereSet n) {ρ : ℝ} (hρ : |ρ| ≤ 2) :
    (fun i ↦ ρ * u i) ∈ ScaledHypercube 2 n := by
  rw [ScaledHypercube_mem_abs _ (by norm_num)]
  intro i
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_coordinate_le_one_of_mem_sphereSet hu i)
    (abs_nonneg ρ)).trans (by simpa using hρ)

theorem spherePenalty_not_localMin_zero {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ¬IsLocalMinOn (fun x ↦ MvPolynomial.eval x (spherePenalty G))
      (ScaledHypercube 2 n) 0 := by
  intro hmin
  obtain ⟨u, hu, hvalue⟩ := spherePolyMin_mem hn G.toMvPolynomial
  have hcont : Continuous (fun s : ℝ ↦ fun i ↦ s * u i) := by fun_prop
  have hlocal : IsLocalMin (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ s * u i)
      (spherePenalty G)) 0 := by
    have htend : Tendsto (fun s : ℝ ↦ fun i ↦ s * u i) (𝓝 0)
        (𝓝[ScaledHypercube 2 n] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa only [ContinuousAt, zero_mul, Pi.zero_def] using
        (hcont.continuousAt (x := (0 : ℝ))), ?_⟩
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact radial_mem_scaledHypercube hu (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    have hzero : IsLocalMinOn (fun x ↦ MvPolynomial.eval x (spherePenalty G))
        (ScaledHypercube 2 n) (fun i ↦ (0 : ℝ) * u i) := by
      simpa only [zero_mul, Pi.zero_def] using hmin
    simpa only [Function.comp_def, IsLocalMin] using
      hzero.comp_of_tendsto (g := fun s : ℝ ↦ fun i ↦ s * u i)
        (by simpa only [zero_mul, Pi.zero_def] using htend)
  obtain ⟨ε, hε, hεmin⟩ := Metric.eventually_nhds_iff.mp hlocal
  let s := min ε 1 / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsε : s < ε := by dsimp [s]; linarith [min_le_left ε 1]
  have hs1 : s < 1 := by dsimp [s]; linarith [min_le_right ε 1]
  have hval := hεmin (y := s) (by simpa [Real.dist_eq, abs_of_pos hs] using hsε)
  dsimp only at hval
  rw [eval_spherePenalty_radial G 0 hu, eval_spherePenalty_radial G s hu] at hval
  have hgap : G.eval u - spherePolyMin G.toMvPolynomial = 0 := sub_eq_zero.mpr hvalue
  rw [hgap] at hval
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hs2' : s ^ 2 < 1 := by nlinarith
  norm_num only [mul_zero, zero_add, zero_pow (by omega : (2 : ℕ) ≠ 0),
    zero_sub, neg_one_sq, mul_one] at hval
  have hbad : 1 ≤ (s ^ 2 - 1) ^ 2 := by nlinarith
  nlinarith [mul_pos hs2 (sub_pos.mpr hs2')]

/-- The radial first derivative, with the positive radial factor separated out. -/
theorem hasDerivAt_spherePenalty_radial {n d : ℕ} (G : Form n (2 * d))
    (hd : 1 ≤ d) {u : Fin n → ℝ} (hu : u ∈ sphereSet n) (ρ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ s * u i) (spherePenalty G))
      (2 * (d : ℝ) * ρ * ((G.eval u - spherePolyMin G.toMvPolynomial) *
        ρ ^ (2 * d - 2) + 4 * (ρ ^ 2 - 1))) ρ := by
  simp_rw [eval_spherePenalty_radial G _ hu]
  convert (((hasDerivAt_id ρ).pow (2 * d)).mul_const
    (G.eval u - spherePolyMin G.toMvPolynomial)).add
    (((((hasDerivAt_id ρ).pow 2).sub_const 1).pow 2).const_mul (2 * (d : ℝ))) using 1
  · rfl
  · have he : 2 * d - 1 = (2 * d - 2) + 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_one, he, pow_succ,
      id_eq, Pi.pow_apply, Nat.reduceSub]
    ring

/-- Inward radial variations rule out every cube local minimum beyond the unit ball. -/
theorem radius_le_one_of_spherePenalty_localMin {n d : ℕ} (G : Form n (2 * d))
    (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) {u : Fin n → ℝ} (hu : u ∈ sphereSet n)
    (hx : (fun i ↦ ρ * u i) ∈ ScaledHypercube 2 n)
    (hmin : IsLocalMinOn (fun x ↦ MvPolynomial.eval x (spherePenalty G))
      (ScaledHypercube 2 n) (fun i ↦ ρ * u i)) : ρ ≤ 1 := by
  have hlocal : IsLocalMinOn
      (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ s * u i) (spherePenalty G))
      (Icc 0 ρ) ρ := by
    apply hmin.comp_continuousOn (g := fun s : ℝ ↦ fun i ↦ s * u i)
    · intro s hs
      change (fun i ↦ s * u i) ∈ ScaledHypercube 2 n
      rw [ScaledHypercube_mem_abs _ (by norm_num)] at hx ⊢
      intro i
      calc
        |s * u i| = s * |u i| := by rw [abs_mul, abs_of_nonneg hs.1]
        _ ≤ ρ * |u i| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
        _ ≤ 2 := by simpa only [abs_mul, abs_of_pos hρ] using hx i
    · fun_prop
    · exact ⟨hρ.le, le_rfl⟩
  have hcone : (0 : ℝ) - ρ ∈ posTangentConeAt (Icc 0 ρ) ρ := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    exact (convex_Icc (𝕜 := ℝ) 0 ρ).segment_subset ⟨hρ.le, le_rfl⟩ ⟨le_rfl, hρ.le⟩
  have hderiv := hasDerivAt_spherePenalty_radial G hd hu ρ
  have hsign := hlocal.hasFDerivWithinAt_nonneg hderiv.hasFDerivAt.hasFDerivWithinAt hcone
  have hgap : 0 ≤ G.eval u - spherePolyMin G.toMvPolynomial :=
    sub_nonneg.mpr (spherePolyMin_le_eval G.toMvPolynomial u hu)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfactor : 0 < 2 * (d : ℝ) * ρ := by positivity
  have hgap' : 0 ≤ (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) :=
    mul_nonneg hgap (pow_nonneg hρ.le _)
  have hnonpos : 2 * (d : ℝ) * ρ * ((G.eval u - spherePolyMin G.toMvPolynomial) *
      ρ ^ (2 * d - 2) + 4 * (ρ ^ 2 - 1)) ≤ 0 := by
    change 0 ≤ (0 - ρ) * (2 * (d : ℝ) * ρ *
      ((G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) +
        4 * (ρ ^ 2 - 1))) at hsign
    nlinarith
  have hrad : (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) +
      4 * (ρ ^ 2 - 1) ≤ 0 := by nlinarith
  nlinarith

theorem scaledHypercube_two_mem_nhds_of_abs_le_one {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) : ScaledHypercube 2 n ∈ 𝓝 x := by
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1, by norm_num, ?_⟩
  intro y hy
  rw [ScaledHypercube_mem_abs _ (by norm_num)]
  intro i
  have hdist : |y i - x i| < 1 := by
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist y x i) hy
  calc
    |y i| ≤ |y i - x i| + |x i| := by simpa using abs_add_le (y i - x i) (x i)
    _ ≤ 2 := by linarith [hx i]

/-- Radial stationarity at an interior cube local minimum. -/
theorem spherePenalty_radial_stationarity {n d : ℕ} (G : Form n (2 * d))
    (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) {u : Fin n → ℝ} (hu : u ∈ sphereSet n)
    (hmin : IsLocalMin (fun x ↦ MvPolynomial.eval x (spherePenalty G))
      (fun i ↦ ρ * u i)) :
    (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) =
      4 * (1 - ρ ^ 2) := by
  have hlocal : IsLocalMin
      (fun s : ℝ ↦ MvPolynomial.eval (fun i ↦ s * u i) (spherePenalty G)) ρ :=
    hmin.comp_of_tendsto (g := fun s : ℝ ↦ fun i ↦ s * u i)
      (show ContinuousAt (fun s : ℝ ↦ fun i ↦ s * u i) ρ by fun_prop)
  have hz := hlocal.hasDerivAt_eq_zero (hasDerivAt_spherePenalty_radial G hd hu ρ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hfactor : 2 * (d : ℝ) * ρ ≠ 0 := ne_of_gt (by positivity)
  have hz' := (mul_eq_zero.mp hz).resolve_left hfactor
  linarith

/-- At positive radius, restriction to a concentric sphere preserves local minimality. -/
theorem sphereLocalMin_of_spherePenalty_localMin {n d : ℕ} (G : Form n (2 * d))
    {ρ : ℝ} (hρ : 0 < ρ) {u : Fin n → ℝ} (hu : u ∈ sphereSet n)
    (hmin : IsLocalMin (fun x ↦ MvPolynomial.eval x (spherePenalty G))
      (fun i ↦ ρ * u i)) : u ∈ sphereLocalMinimizerSet G.toMvPolynomial := by
  refine ⟨hu, ?_⟩
  have hlocal : IsLocalMin
      (fun y : Fin n → ℝ ↦ MvPolynomial.eval (fun i ↦ ρ * y i) (spherePenalty G)) u :=
    hmin.comp_of_tendsto (g := fun y : Fin n → ℝ ↦ fun i ↦ ρ * y i)
      ((continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousAt)
  filter_upwards [hlocal.isLocalMinOn (sphereSet n), self_mem_nhdsWithin] with y hle hy
  rw [eval_spherePenalty_radial G ρ hu, eval_spherePenalty_radial G ρ hy] at hle
  have hle' : ρ ^ (2 * d) * (G.eval u - spherePolyMin G.toMvPolynomial) ≤
      ρ ^ (2 * d) * (G.eval y - spherePolyMin G.toMvPolynomial) := by linarith
  change G.eval u ≤ G.eval y
  nlinarith [pow_pos hρ (2 * d)]

/-- The complete classification needed by the Hessian transfer. Finiteness, uniqueness,
and a prescribed number of sphere local minima are not assumed. -/
theorem spherePenalty_localMin_radial_data {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ ScaledHypercube 2 n)
    (hmin : IsLocalMinOn (fun y ↦ MvPolynomial.eval y (spherePenalty G))
      (ScaledHypercube 2 n) x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ u : Fin n → ℝ,
      u ∈ sphereLocalMinimizerSet G.toMvPolynomial ∧ x = (fun i ↦ ρ * u i) ∧
      (1 / 2 : ℝ) ≤ ρ ^ 2 ∧ ρ ^ 2 ≤ 1 ∧
      (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) =
        4 * (1 - ρ ^ 2) := by
  have hx0 : x ≠ 0 := by
    intro heq
    subst x
    exact spherePenalty_not_localMin_zero G hn hd hmin
  obtain ⟨ρ, hρ, u, hu, rfl⟩ := exists_positive_radial_representation hx0
  have hρ1 := radius_le_one_of_spherePenalty_localMin G hd hρ hu hx hmin
  have hcoord : ∀ i, |ρ * u i| ≤ 1 := by
    intro i
    rw [abs_mul, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left (abs_coordinate_le_one_of_mem_sphereSet hu i)
      hρ.le).trans (by simpa using hρ1)
  have hlocal := hmin.isLocalMin (scaledHypercube_two_mem_nhds_of_abs_le_one hcoord)
  have hdir := sphereLocalMin_of_spherePenalty_localMin G hρ hu hlocal
  have hstat := spherePenalty_radial_stationarity G hd hρ hu hlocal
  have hgap : 0 ≤ G.eval u - spherePolyMin G.toMvPolynomial :=
    sub_nonneg.mpr (spherePolyMin_le_eval G.toMvPolynomial u hu)
  have hgap2 : G.eval u - spherePolyMin G.toMvPolynomial ≤ 2 := by
    have hf := (abs_le.mp (hunit u hu)).2
    have hm := (abs_le.mp (abs_spherePolyMin_le_one G hn hunit)).1
    linarith
  have hpow : ρ ^ (2 * d - 2) ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hprod : (G.eval u - spherePolyMin G.toMvPolynomial) * ρ ^ (2 * d - 2) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hpow hgap).trans (by simpa using hgap2)
  exact ⟨ρ, hρ, u, hdir, rfl, by linarith, by nlinarith, hstat⟩

/-- The radial extension has no local minima on the boundary of the larger cube. -/
theorem spherePenalty_localMin_coordinates {n d : ℕ} (G : Form n (2 * d))
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hunit : ∀ u ∈ sphereSet n, |G.eval u| ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ ScaledHypercube 2 n)
    (hmin : IsLocalMinOn (fun y ↦ MvPolynomial.eval y (spherePenalty G))
      (ScaledHypercube 2 n) x) : ∀ i, |x i| ≤ 1 := by
  obtain ⟨ρ, hρ, u, hu, rfl, _, hρsq, _⟩ :=
    spherePenalty_localMin_radial_data G hn hd hunit hx hmin
  intro i
  rw [abs_mul, abs_of_pos hρ]
  exact (mul_le_mul_of_nonneg_left (abs_coordinate_le_one_of_mem_sphereSet hu.1 i)
    hρ.le).trans (by nlinarith)

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
