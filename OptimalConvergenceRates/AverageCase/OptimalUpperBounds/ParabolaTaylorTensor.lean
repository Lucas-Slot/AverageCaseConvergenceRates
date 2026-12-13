import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryParabolaGerm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPolarization
import Mathlib.Analysis.Analytic.OfScalars

/-! Ordinary Taylor coefficients on the physical parabola. The affine
tangent and the bend can lie in any complex normed space. -/

noncomputable section

open Set Metric Filter Finset Complex Polynomial Asymptotics
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem polynomial_series_at_zero (P : ℂ[X]) :
    HasFPowerSeriesAt (fun z ↦ P.eval z) (FormalMultilinearSeries.ofScalars ℂ P.coeff) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards with z
  simp only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,Polynomial.eval_eq_sum,Polynomial.sum]
  rw [show (∑ e ∈ P.support, P.coeff e*z^e) = ∑ e ∈ P.support, z^e*P.coeff e from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm ..]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp [Polynomial.notMem_support_iff.mp hi]

theorem coeff_zero_of_germ_error {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {m k : ℕ} (hk : k < m)
    (h : f =O[𝓝 0] fun z ↦ ‖z‖^m) : p.coeff k=0 := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  have he := hp.analyticAt.eventually_analyticAt.and hb.bound
  obtain ⟨R,hR,HR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  apply coeff_zero_of_power_error hp hR hC.le (fun z hz ↦ (HR hz).1.differentiableAt.differentiableWithinAt) m _ hk
  intro z hz
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using (HR hz).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The order-`M-1` ambient Taylor polynomial restricted to the parabola
`x + z ℓ + z² w`. A monomial using `j` tangent slots and `n-j` bends
has degree `2n-j` on this curve. -/
def parabolaTaylorPolynomial (f : E → ℂ) (x ℓ w : E) (M : ℕ) : ℂ[X] :=
  ∑ n ∈ range M, ∑ j ∈ range (n+1), monomial (j+2*(n-j))
    ((n.choose j : ℂ)*iteratedFDeriv ℂ n f x (vertexAxes ℓ w n (n-j))/(n.factorial:ℂ))

private theorem parabola_polynomial_eval {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} {x : E}
    (hp : HasFPowerSeriesAt f p x) (ℓ w : E) (M : ℕ) (z : ℂ) :
    (parabolaTaylorPolynomial f x ℓ w M).eval z = p.partialSum M (z • ℓ + z^2 • w) := by
  obtain ⟨ρ,H⟩ := hp
  simp only [parabolaTaylorPolynomial,eval_finsetSum,eval_monomial,FormalMultilinearSeries.partialSum]
  apply Finset.sum_congr rfl
  intro n hn
  apply mul_left_cancel₀ (a := (n.factorial:ℂ)) (by exact_mod_cast n.factorial_ne_zero)
  rw [show (n.factorial:ℂ)*p n (fun _ ↦ z • ℓ + z^2 • w) =
    iteratedFDeriv ℂ n f x (fun _ ↦ z • ℓ + z^2 • w) by simpa [nsmul_eq_mul] using H.factorial_smul _ n,
    vertex_diagonal_expansion H.analyticAt ℓ w z (z^2) n,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add,pow_mul]
  field_simp [show (n.factorial:ℂ) ≠ 0 by exact_mod_cast n.factorial_ne_zero]
  <;> ring

/-- Coefficients below `M` on a quadratic curve depend only on the
ambient Taylor polynomial of order `M-1`. -/
theorem parabola_tensor_coeff {f : E → ℂ} {x ℓ w : E} (hf : AnalyticAt ℂ f x)
    {q : FormalMultilinearSeries ℂ ℂ ℂ} (hq : HasFPowerSeriesAt (fun z : ℂ ↦ f (x+(z • ℓ+z^2 • w))) q 0)
    {M k : ℕ} (hk : k < M) : q.coeff k=(parabolaTaylorPolynomial f x ℓ w M).coeff k := by
  obtain ⟨p,hp⟩ := hf
  let v (z : ℂ) := z • ℓ+z^2 • w
  let Q := parabolaTaylorPolynomial f x ℓ w M
  have hQ : ∀ z, Q.eval z=p.partialSum M (v z) := parabola_polynomial_eval hp ℓ w M
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have hc : Continuous v := (continuous_id.smul continuous_const).add ((continuous_id.pow 2).smul continuous_const)
    simpa [v] using (hc.continuousAt (x := 0)).tendsto
  have he := (hp.isBigO_sub_partialSum_pow M).comp_tendsto hv
  have hscale : (fun z ↦ ‖v z‖) =O[𝓝 0] (fun z : ℂ ↦ ‖z‖) := by
    apply IsBigO.of_bound (‖ℓ‖+‖w‖)
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    have h₁ := (mem_ball_zero_iff.mp hz).le
    simp only [Real.norm_eq_abs,abs_norm]
    have hn := norm_add_le (z • ℓ) (z^2 • w)
    rw [norm_smul,norm_smul,norm_pow] at hn
    have hz₂ : ‖z‖^2 ≤ ‖z‖ := by nlinarith only [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr h₁)]
    exact hn.trans (by nlinarith only [mul_le_mul_of_nonneg_right hz₂ (norm_nonneg w)])
  have hB : (fun z : ℂ ↦ f (x+v z)-Q.eval z) =O[𝓝 0] (fun z ↦ ‖z‖^M) := by
    simp only [hQ]
    exact he.trans (hscale.pow M)
  have H := coeff_zero_of_germ_error (hq.sub (polynomial_series_at_zero Q)) hk hB
  change q.coeff k-(FormalMultilinearSeries.ofScalars ℂ Q.coeff).coeff k=0 at H
  simpa using sub_eq_zero.mp H

theorem parabola_fifth_tensor {f : E → ℂ} {x ℓ w : E} (hf : AnalyticAt ℂ f x)
    {q : FormalMultilinearSeries ℂ ℂ ℂ} (hq : HasFPowerSeriesAt (fun z : ℂ ↦ f (x+(z • ℓ+z^2 • w))) q 0) :
    q.coeff 5 = iteratedFDeriv ℂ 5 f x (vertexAxes ℓ w 5 0)/120 +
      iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 1)/6 +
      iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 2)/2 := by
  rw [parabola_tensor_coeff hf hq (by decide : 5 < 6)]
  norm_num [parabolaTaylorPolynomial,Finset.sum_range_succ,finsetSum_coeff,coeff_monomial,Nat.choose,Nat.factorial]
  <;> ring

theorem parabola_quartic_tensor {f : E → ℂ} {x ℓ w : E} (hf : AnalyticAt ℂ f x)
    {q : FormalMultilinearSeries ℂ ℂ ℂ} (hq : HasFPowerSeriesAt (fun z : ℂ ↦ f (x+(z • ℓ+z^2 • w))) q 0) :
    q.coeff 4 = iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 0)/24 +
      iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 1)/2 +
      iteratedFDeriv ℂ 2 f x (vertexAxes ℓ w 2 2)/2 := by
  rw [parabola_tensor_coeff hf hq (by decide : 4 < 5)]
  norm_num [parabolaTaylorPolynomial,Finset.sum_range_succ,finsetSum_coeff,coeff_monomial,Nat.choose,Nat.factorial]
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
