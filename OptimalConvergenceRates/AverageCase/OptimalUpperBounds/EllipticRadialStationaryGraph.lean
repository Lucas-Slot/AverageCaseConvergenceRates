import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticScalarFixedPoint
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The radial change for the smooth elliptic conic. Freezing the radial
quadratic at its value a on the conic gives a scalar equation on the
entire parameter bidisk. Its analytic solution and uniqueness persist on
that whole domain. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def ellipticFiberDerivative (e : E × ℂ → ℂ) (z : E × ℂ) : ℂ := fderiv ℂ e z (0,1)

theorem ellipticFiberDerivative_analytic {e : E × ℂ → ℂ} {z : E × ℂ} (he : AnalyticAt ℂ e z) :
    AnalyticAt ℂ (ellipticFiberDerivative e) z :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)).analyticAt _).comp he.fderiv

theorem ellipticFiberDerivative_hasDerivAt {e : E × ℂ → ℂ} {x : E} {t : ℂ} (he : AnalyticAt ℂ e (x,t)) :
    HasDerivAt (fun w : ℂ ↦ e (x,w)) (ellipticFiberDerivative e (x,t)) t :=
  he.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

theorem elliptic_fiber_derivative_bound {e : E × ℂ → ℂ} {x : E} {V : ℝ} {t : ℂ}
    (ht : ‖t‖ ≤ 1/2) (he : ∀ w : ℂ, ‖w‖ ≤ 1 → AnalyticAt ℂ e (x,w) ∧ ‖e (x,w)‖ ≤ V) :
    ‖ellipticFiberDerivative e (x,t)‖ ≤ 2*V := by
  have hinc (w : ℂ) (hw : w ∈ closedBall t (1/2)) : ‖w‖ ≤ 1 := by
    have hwt : ‖w-t‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw
    linarith only [norm_sub_norm_le w t,hwt,ht]
  have hV : AnalyticOnNhd ℂ (fun w : ℂ ↦ e (x,w)) (closedBall t (1/2)) := fun w hw ↦
    (he w (hinc w hw)).1.comp (analyticAt_const.prod analyticAt_id)
  have hdiff : DiffContOnCl ℂ (fun w : ℂ ↦ e (x,w)) (ball t (1/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball t (by norm_num : (1/2 : ℝ) ≠ 0)]
    exact hV.differentiableOn
  have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1/2) hdiff
    (fun w hw ↦ (he w (hinc w (sphere_subset_closedBall hw))).2)
  rw [(ellipticFiberDerivative_hasDerivAt (he t (ht.trans (by norm_num))).1).deriv] at H
  linarith only [H]

def ellipticRadialDenominator (a : ℝ) (t : ℂ) : ℂ := 4*(a : ℂ)^2*(1+t)*(2+t)

theorem ellipticRadialDenominator_lower {a : ℝ} (ha : 0 < a) {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    3*a^2 ≤ ‖ellipticRadialDenominator a t‖ := by
  have H (j : ℂ) : ‖j‖-‖t‖ ≤ ‖j+t‖ := by simpa using norm_sub_norm_le j (-t)
  have h₁ : (1/2 : ℝ) ≤ ‖1+t‖ := by have h := H 1; norm_num at h; linarith
  have h₂ : (3/2 : ℝ) ≤ ‖2+t‖ := by have h := H 2; norm_num at h; linarith
  simp only [ellipticRadialDenominator,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha.le]
  norm_num only [Complex.norm_ofNat]
  calc 3*a^2 = (4*a^2)*((1/2)*(3/2)) := by ring
       _ ≤ (4*a^2)*(‖1+t‖*‖2+t‖) := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)) (by positivity)
       _ = _ := by ring

theorem elliptic_radial_curve_deriv {e : E × ℂ → ℂ} {x : E} {t : ℂ} (a : ℝ)
    (he : AnalyticAt ℂ e (x,t)) :
    HasDerivAt (fun w : ℂ ↦ (a : ℂ)^2*((1+w)^2-1)^2+e (x,w))
      (ellipticRadialDenominator a t*t + ellipticFiberDerivative e (x,t)) t := by
  have H := ((((((hasDerivAt_id t).const_add 1).pow 2).sub_const 1).pow 2).const_mul ((a:ℂ)^2)).add
    (ellipticFiberDerivative_hasDerivAt he)
  convert! H using 1 <;> first | rfl | (simp [ellipticRadialDenominator,Pi.pow_apply]; ring)

/-- At each parameter the unperturbed profile in its radial variable is
a²((1+t)²−1)². The perturbation is allowed to be any analytic function of
the parameter and the radial variable. -/
theorem elliptic_radial_stationary_graph {U : Set E} (hU : IsOpen U) {a V : ℝ} (ha : 0 < a)
    (hsmall : V/a^2 ≤ 1/16) {e : E × ℂ → ℂ}
    (he : ∀ x ∈ U, ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ e (x,t) ∧ ‖e (x,t)‖ ≤ V) :
    ∃ G : E → ℂ, ∀ x ∈ U, AnalyticAt ℂ G x ∧ ‖G x‖ ≤ V/a^2 ∧
      ellipticRadialDenominator a (G x)*G x + ellipticFiberDerivative e (x,G x) = 0 ∧
      HasDerivAt (fun t : ℂ ↦ (a : ℂ)^2*((1+t)^2-1)^2+e (x,t)) 0 (G x) ∧
      ∀ t : ℂ, ‖t‖ ≤ 1/4 → ellipticRadialDenominator a t*t + ellipticFiberDerivative e (x,t) = 0 → t = G x := by
  let T (p : E × ℂ) := -ellipticFiberDerivative e p/ellipticRadialDenominator a p.2
  have hn {t : ℂ} (ht : ‖t‖ ≤ 1/2) : ellipticRadialDenominator a t ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 3*a^2).trans_le (ellipticRadialDenominator_lower ha ht))
  have hT (x : E) (hx : x ∈ U) (t : ℂ) (ht : ‖t‖ ≤ 1/2) :
      AnalyticAt ℂ T (x,t) ∧ ‖T (x,t)‖ ≤ V/a^2 := by
    have e₀ := (he x hx t (ht.trans (by norm_num))).1
    have d₀ : AnalyticAt ℂ (fun p : E × ℂ ↦ ellipticRadialDenominator a p.2) (x,t) := by
      exact (analyticAt_const.mul (analyticAt_const.add analyticAt_snd)).mul (analyticAt_const.add analyticAt_snd)
    refine ⟨(ellipticFiberDerivative_analytic e₀).neg.div d₀ (hn ht),?_⟩
    have H := elliptic_fiber_derivative_bound ht (he x hx)
    have hV₀ := (norm_nonneg _).trans (he x hx 0 (by norm_num)).2
    rw [show ‖T (x,t)‖ = ‖ellipticFiberDerivative e (x,t)‖/‖ellipticRadialDenominator a t‖ by simp [T,norm_div]]
    calc _ ≤ (3*V)/(3*a^2) := div_le_div₀ (by positivity) (by linarith only [H,hV₀]) (by positivity) (ellipticRadialDenominator_lower ha ht)
         _ = _ := by ring
  obtain ⟨G,hG⟩ := elliptic_scalar_fixed_point hU hsmall hT
  refine ⟨G,?_⟩
  intro x hx
  obtain ⟨hG₀,hfix,hA,huniq⟩ := hG x hx
  have hhalf : ‖G x‖ ≤ 1/2 := hG₀.trans (hsmall.trans (by norm_num))
  have heq (t : ℂ) (ht : ‖t‖ ≤ 1/2) : T (x,t) = t ↔
      ellipticRadialDenominator a t*t + ellipticFiberDerivative e (x,t) = 0 := by
    change -ellipticFiberDerivative e (x,t)/ellipticRadialDenominator a t=t ↔ _
    rw [div_eq_iff (hn ht)]
    constructor <;> intro H <;> linear_combination -H
  have H := (heq (G x) hhalf).mp hfix
  refine ⟨hA,hG₀,H,?_,fun t ht ht₀ ↦ huniq t ht ((heq t (ht.trans (by norm_num))).mpr ht₀)⟩
  simpa only [H] using elliptic_radial_curve_deriv a (he x hx _ (hhalf.trans (by norm_num))).1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
