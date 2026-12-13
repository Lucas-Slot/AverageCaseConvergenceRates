import OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Repair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Powered, peak-normalized Dirichlet kernels for analytic-square gluing. -/

noncomputable section

open Finset Polynomial MeasureTheory
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

open QuarticConvergence SphereBallTransfers

def peakKernel (l : ℕ) : Polynomial ℝ :=
  C ((2*(l:ℝ)+1)⁻¹) * sphereDirichletPolynomial l

theorem peakKernel_degree (l : ℕ) : (peakKernel l).natDegree ≤ l := by
  apply Polynomial.natDegree_mul_le.trans
  simpa using sphereDirichletPolynomial_natDegree_le l

theorem peakKernel_eval (l : ℕ) (x : ℝ) :
    (peakKernel l).eval x = (sphereDirichletPolynomial l).eval x / (2*l+1) := by
  simp [peakKernel, div_eq_inv_mul]

theorem peakKernel_abs_le_one (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(peakKernel l).eval x| ≤ 1 := by
  rw [peakKernel_eval, abs_div, abs_of_pos (by positivity : 0 < 2*(l:ℝ)+1), div_le_one (by positivity)]
  exact abs_sphereDirichletPolynomial_eval_le l hx

theorem peakKernel_decay (l : ℕ) {θ : ℝ} (hθ : 0 < θ) (hπ : θ ≤ Real.pi) :
    |(peakKernel l).eval (Real.cos θ)| ≤ Real.pi / (θ*(2*l+1)) := by
  rw [peakKernel_eval, abs_div, abs_of_pos (by positivity : 0 < 2*(l:ℝ)+1), ← div_div]
  exact div_le_div_of_nonneg_right (abs_sphereDirichletPolynomial_eval_cos_le_pi_div l hθ hπ) (by positivity)

private theorem peakKernel_lower (l : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    1 - (l:ℝ)*θ ≤ (peakKernel l).eval (Real.cos θ) := by
  rw [peakKernel_eval, le_div_iff₀ (by positivity), sphereDirichletPolynomial_eval_cos]
  have hs : ∑ _j ∈ range l, (1-(l:ℝ)*θ) ≤ ∑ j ∈ range l, Real.cos ((j+1)*θ) := by
    apply sum_le_sum
    intro j hj
    have hjl : ((j:ℝ)+1) ≤ l := by
      exact_mod_cast Nat.succ_le_iff.mpr (mem_range.mp hj)
    have h := (abs_le.mp (Real.abs_cos_sub_cos_le (((j:ℝ)+1)*θ) 0)).1
    rw [Real.cos_zero, sub_zero, abs_of_nonneg (by positivity)] at h
    linarith [mul_le_mul_of_nonneg_right hjl hθ]
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hθ]

/-- At angular distance `1/(8lm)` the squared kernel of power `2m` still
carries at least half the height of its peak. -/
theorem peakKernel_near {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) {θ : ℝ}
    (hθ : 0 ≤ θ) (hsmall : θ ≤ 1/(8*(l:ℝ)*m)) :
    1/2 ≤ ((peakKernel l).eval (Real.cos θ))^(4*m) := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := (le_div_iff₀ (by positivity : 0 < 8*(l:ℝ)*m)).mp hsmall
  have hlt : (l:ℝ)*θ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hm' (mul_nonneg hl'.le hθ)]
  have hbern := one_add_mul_le_pow_of_sq_nonneg (sq_nonneg (-(l:ℝ)*θ))
    (sq_nonneg (1+(-(l:ℝ)*θ))) (by linarith : 0 ≤ 2+(-(l:ℝ)*θ)) (4*m)
  push_cast at hbern
  apply le_trans _ (pow_le_pow_left₀ (by linarith) (peakKernel_lower l hθ) (4*m))
  have hh : 1+(-(l:ℝ)*θ) = 1-l*θ := by ring
  rw [hh] at hbern
  nlinarith

/-- An angular cap gives a polynomial lower normalization uniformly in the center. -/
theorem powered_kernel_mass_lower {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ {l m : ℕ}, 1 ≤ l → 1 ≤ m → ∀ x : sphereSet n,
      c / ((8*l*m:ℕ):ℝ)^(n-1) ≤
        ∫ y : sphereSet n, ((peakKernel l).eval (∑ i, y.val i * x.val i))^(4*m) ∂normalizedSphereMeasure n := by
  obtain ⟨c,hc,hcap⟩ := normalizedSphereMeasure_angularCap_lower_bound hn
  refine ⟨c/2, by positivity, ?_⟩
  intro l m hl hm x
  let k := 8*l*m
  let S := sphereAngularCap x (1/(k:ℝ))
  have hs := measurableSet_sphereAngularCap x (1/(k:ℝ))
  haveI := normalizedSphereMeasure_isProbability n (by omega)
  let f (y : sphereSet n) := ((peakKernel l).eval (∑ i, y.val i * x.val i))^(4*m)
  have hcont : Continuous f := by
    apply Continuous.pow
    apply (peakKernel l).continuous.comp
    exact continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  have hint : Integrable f (normalizedSphereMeasure n) := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hf (y : sphereSet n) : 0 ≤ f y := by
    dsimp [f]
    rw [show 4*m = 2*(2*m) by omega, pow_mul]
    positivity
  have hlower (y : sphereSet n) (hy : y ∈ S) : (1/2:ℝ) ≤ f y := by
    unfold f
    rw [← cos_sphereAngularDistance y x]
    apply peakKernel_near hl hm (sphereAngularDistance_nonneg ..)
    change sphereAngularDistance y x ≤ 1 / (k:ℝ) at hy
    simpa [k] using hy
  have hh := setIntegral_mono_on (μ := normalizedSphereMeasure n) (s := S)
    (integrable_const (1/2 : ℝ)).integrableOn hint.integrableOn hs hlower
  rw [setIntegral_const, smul_eq_mul] at hh
  have hset := setIntegral_le_integral hint (ae_of_all _ hf) (s := S)
  have hK := hcap k (by dsimp [k]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)) x
  change _ ≤ (normalizedSphereMeasure n).real S at hK
  change _ ≤ ∫ y, f y ∂normalizedSphereMeasure n
  apply le_trans _ (hh.trans hset)
  calc c / 2 / ((8*l*m:ℕ):ℝ)^(n-1) = (c / (k:ℝ)^(n-1)) * (1/2) := by dsimp [k]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hK (by norm_num)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
