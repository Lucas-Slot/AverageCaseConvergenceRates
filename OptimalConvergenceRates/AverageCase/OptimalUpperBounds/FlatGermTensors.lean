import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatParabolaFifth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A holomorphic germ bounded by a power of its argument has zero full
derivative tensors up to that order. Cauchy estimates on shrinking balls
also treat the mixed hard and soft components. -/

noncomputable section

open Set Metric Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem tensor_zero_of_power_error {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} (hf : AnalyticAt ℂ f 0)
    {C : ℝ} (hC : 0 ≤ C) {m k : ℕ} (hk : k < m) (h : ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ C*‖z‖^m) :
    iteratedFDeriv ℂ k f 0=0 := by
  obtain ⟨R,hR,HR⟩ := Metric.nhds_basis_ball.mem_iff.mp (hf.eventually_analyticAt.and h)
  let A := C*(4*((k:ℝ)+1))^k
  have hA : 0 ≤ A := by dsimp [A]; positivity
  by_contra hn
  let v := ‖iteratedFDeriv ℂ k f 0‖
  have hv : 0 < v := norm_pos_iff.mpr hn
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min hR zero_lt_one) (div_pos hv (by positivity : 0 < A+1)))
  have hrR := (lt_min_iff.mp (lt_min_iff.mp hr').1).1
  have hr₁ := (lt_min_iff.mp (lt_min_iff.mp hr').1).2
  let d := r/(2*((k:ℝ)+1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hkd : (k:ℝ)*d < r := by
    dsimp only [d]
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) hr.le,hr]
  have hb (z : E) (hz : z ∈ ball 0 r) : ‖f z‖ ≤ C*r^m :=
    ((HR (ball_subset_ball hrR.le hz)).2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le m) hC)
  have H := chart_iteratedFDeriv_bound hd (fun z hz ↦ (HR (ball_subset_ball hrR.le hz)).1)
    hb k (mem_ball_self (x := (0:E)) (sub_pos.mpr hkd))
  have hdiv : 2/d=4*((k:ℝ)+1)/r := by dsimp [d]; field_simp <;> ring
  have he : (2/d)^k*(C*r^m)=A*r^(m-k) := by
    rw [hdiv,div_pow,show r^m=r^k*r^(m-k) by rw [←pow_add,Nat.add_sub_of_le hk.le]]
    dsimp only [A]
    field_simp
    <;> ring
  have hpow : r^(m-k) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr₁.le (by omega : 1 ≤ m-k)
  have H' := H.trans (he.le.trans (mul_le_mul_of_nonneg_left hpow hA))
  change v ≤ A*r at H'
  have := (lt_div_iff₀ (by positivity : 0 < A+1)).mp (lt_min_iff.mp hr').2
  linarith

theorem flat_composition_tensors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E → ℂ} {I : E → E} (hf : AnalyticAt ℂ f 0) (hI : AnalyticAt ℂ I 0) (hI₀ : I 0=0)
    {C : ℝ} (hC : 0 ≤ C) {m : ℕ} (hflat : ∀ᶠ x in 𝓝 0, ‖I x-x‖ ≤ C*‖x‖^m) {k : ℕ} (hk : k < m) :
    iteratedFDeriv ℂ k (f ∘ I) 0=iteratedFDeriv ℂ k f 0 := by
  have hcomp := (hI₀.symm ▸ hf).comp hI
  have he : ‖fderiv ℂ f 0‖ < ‖fderiv ℂ f 0‖+1 := by linarith
  have h := tensor_zero_of_power_error (hcomp.sub hf) (mul_nonneg ((norm_nonneg _).trans he.le) hC) hk
    (flat_composition_value_bound hf hI.continuousAt hI₀ he hflat)
  have hd := iteratedFDeriv_sub_apply (i := k) hcomp.contDiffAt hf.contDiffAt
  exact sub_eq_zero.mp (hd.symm.trans h)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
