import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.CapScaling
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ObstructionGap
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RootTaylorComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A degree-limited sphere SOS of a perturbation would approximate the separated
quartic by a quadratic SOS on the unit ball. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers

private theorem scaled_square_error {E : Type*} [SeminormedAddCommGroup E] (v w : E)
    {r M B z : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hv : ‖v‖ ≤ 2 * M * r^2) (hd : ‖v-w‖ ≤ B*z*r^2) :
    |‖v‖^2 / r^4 - ‖w‖^2 / r^4| ≤ B*(4*M+B)*z := by
  have ha := (abs_norm_sub_norm_le v w).trans hd
  have hb : ‖v‖ + ‖w‖ ≤ (4*M+B)*r^2 := by
    have := (abs_le.mp ha).1
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hB) (sq_nonneg r)]
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hr _), div_le_iff₀ (pow_pos hr _),
    sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc _ ≤ ((4*M+B)*r^2) * (B*z*r^2) := mul_le_mul hb ha (abs_nonneg _) (by positivity)
       _ = _ := by ring

private theorem projected_square_error {h d m k : ℕ} {c r ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hr : 0 < r) (hk : 2 ≤ k)
    (hkr : (k : ℝ)*r ≤ 1) (A : MvPolynomial (Fin (4+h)) ℝ)
    (q : Fin m → MvPolynomial (Fin (4+h)) ℝ) (hq : ∀ j, (q j).totalDegree ≤ k)
    (hpert : ∀ x ∈ sphereSet (4+h), |eval x A| ≤ ε * perturbationWeight r x)
    (hsos : ∀ x ∈ sphereSet (4+h), eval x (rescaledFamily h d c r + A) = ∑ j, (eval x (q j))^2)
    (s : ℝ) (hs : s ∈ Set.Icc 0 1) (u : Fin 3 → ℝ) (hu : ∑ i, u i^2 = 1) :
    let M := Real.sqrt (6+c)
    let B := (375 * Real.exp 2)*M
    |eval (poleCircle h u (r*s)) (rescaledFamily h d c r + A) / r^4 -
      eval (fun i ↦ s*u i) (∑ j, capScale r (rootQuadratic (q j))^2)| ≤ B*(4*M+B)*(k*r) := by
  intro M B
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let t := r*s
  have ht : t ∈ Set.Icc 0 r :=
    ⟨mul_nonneg hr.le hs.1, by simpa [t] using mul_le_mul_of_nonneg_left hs.2 hr.le⟩
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ eval (poleCircle h u t) (q j))
  let w : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun j ↦ eval (fun i ↦ t*u i) (rootQuadratic (q j)))
  have hb (a : ℝ) : ‖rootVector q u (a:ℂ)‖ ≤ M*(r^2+Real.sin a^2) :=
    (rootVector_envelope hc hε A q hpert hsos u hu a).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith : 5+c+ε ≤ 6+c)) (by positivity))
  have hv : ‖v‖ = ‖rootVector q u (t:ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, rootVector_norm_sq]
  have hsin : Real.sin t^2 ≤ r^2 :=
    Real.sin_sq_le_sq.trans (pow_le_pow_left₀ ht.1 ht.2 2)
  have hv' : ‖v‖ ≤ 2*M*r^2 := by
    rw [hv]
    exact (hb t).trans (by nlinarith [mul_le_mul_of_nonneg_left hsin hM])
  have hd : ‖v-w‖ ≤ B*(k*r)*r^2 := (rootQuadratic_error q hq u hu hk hr hkr hM hb ht).trans (by
    calc B*k*t^3 ≤ B*k*r^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 3) (by positivity)
         _ = _ := by ring)
  have he := scaled_square_error v w hr hM hB (by positivity : 0 ≤ (k:ℝ)*r) hkr hv' hd
  rw [hsos _ (poleCircle_mem hu _), eval_capScale_squares]
  have hv2 : ‖v‖^2 = ∑ j, (eval (poleCircle h u t) (q j))^2 := EuclideanSpace.real_norm_sq_eq _
  rw [hv2] at he
  simpa only [w, t, mul_assoc] using he

/-- Uniform nonexistence of root-degree-`k` representations, at all small radii
with `k*r` bounded above by a fixed positive constant. -/
theorem exists_robust_obstruction :
    ∃ c ε b : ℝ, 0 < c ∧ 0 < ε ∧ ε ≤ min c 1 / 6 ∧ 0 < b ∧ b ≤ 1 ∧
      ∀ {h d k : ℕ} {r : ℝ}, 2 ≤ k → 0 < r → r ≤ b → (k:ℝ)*r ≤ b →
      ∀ A : MvPolynomial (Fin (4+h)) ℝ,
      (∀ x ∈ sphereSet (4+h), |eval x A| ≤ ε * perturbationWeight r x) →
      ∀ (m : ℕ) (q : Fin m → MvPolynomial (Fin (4+h)) ℝ), (∀ j, (q j).totalDegree ≤ k) →
      ¬ ∀ x ∈ sphereSet (4+h), eval x (rescaledFamily h d c r + A) = ∑ j, (eval x (q j))^2 := by
  obtain ⟨c, δ, hc, hδ, hsep⟩ := exists_affineProfile_separated
  obtain ⟨r₀, hr₀, hlim⟩ := rescaledFamily_poleCircle_limit c (show 0 < δ/4 by positivity)
  let ε := min (min c 1 / 6) (δ/8)
  let M := Real.sqrt (6+c)
  let B := (375*Real.exp 2)*M
  let C₀ := B*(4*M+B)
  have hM : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hC : 0 < C₀ := by dsimp [C₀, B]; positivity
  let b := min (min 1 r₀) (δ/(4*C₀))
  have hb : 0 < b := lt_min (lt_min zero_lt_one hr₀) (by positivity)
  have hb1 : b ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε' : ε ≤ min c 1 / 6 := min_le_left ..
  have hε1 : ε ≤ 1 := by linarith [min_le_right c 1]
  refine ⟨c, ε, b, hc, hε, hε', hb, hb1, ?_⟩
  intro h d k r hk hr hrb hkr A hpert m q hq hsos
  let S := ∑ j, capScale r (rootQuadratic (q j))^2
  obtain ⟨x, hx, hxδ⟩ := hsep S ⟨⟨m, _, rfl, fun j ↦
    (capScale_degree ..).trans (rootQuadratic_degree (q j))⟩⟩
  obtain ⟨s,u,hs,hu,rfl⟩ := unitBall_radial hx
  let y := poleCircle h u (r*s)
  let H := rescaledFamily h d c r
  have h1 : |eval y H / r^4 - eval (fun i ↦ s*u i) (affineProfile c)| ≤ δ/4 :=
    hlim hr (hrb.trans ((min_le_left ..).trans (min_le_right ..))) hs u hu
  have hsine : Real.sin (r*s)^4 ≤ r^4 := by
    have ht : |r*s| ≤ r := by rw [abs_of_nonneg (mul_nonneg hr.le hs.1)]
                              ; simpa using mul_le_mul_of_nonneg_left hs.2 hr.le
    have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans ht) 4
    rwa [show |Real.sin (r*s)|^4 = Real.sin (r*s)^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]] at hh
  have h2 : |eval y A / r^4| ≤ 2*ε := by
    have hh := hpert y (poleCircle_mem hu _)
    rw [weight_poleCircle (r := r) hu] at hh
    rw [abs_div, abs_of_pos (pow_pos hr _), div_le_iff₀ (pow_pos hr _)]
    nlinarith [mul_le_mul_of_nonneg_left hsine hε.le]
  have h3 : |eval y (H+A) / r^4 - eval (fun i ↦ s*u i) S| ≤ C₀*(k*r) :=
    projected_square_error hc.le hε.le hε1 hr hk (hkr.trans hb1) A q hq hpert hsos s hs u hu
  have hCt : C₀*((k:ℝ)*r) ≤ δ/4 := by
    have hkb := hkr.trans (min_le_right (min 1 r₀) (δ/(4*C₀)))
    have hh := (le_div_iff₀ (by positivity : 0 < 4*C₀)).mp hkb
    linarith
  rw [map_add, add_div] at h3
  have he8 : ε ≤ δ/8 := min_le_right .. 
  rw [abs_le] at h1 h2 h3
  have : |eval (fun i ↦ s*u i) (affineProfile c) - eval (fun i ↦ s*u i) S| < δ := by
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact this.not_ge hxδ

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
