import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMidpoint
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRows

/-! # The trace-free center of the true fourth Taylor polynomial

The center comes from the quartic and the cubic alone. The real trace equations are a
two by two linear system which is uniformly invertible in the normalized midpoint chart. -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def cubicTraceX (q : ℝ[X]) : ℝ := (3*q.coeff 3 + q.coeff 1)/4
def cubicTraceY (q : ℝ[X]) : ℝ := (q.coeff 2 + 3*q.coeff 0)/4

theorem cubic_trace_decomposition (q : ℝ[X]) (hd : q.natDegree ≤ 3) :
    q = circleHarmonic 3 ((q.coeff 3 - q.coeff 1)/4) ((q.coeff 2 - q.coeff 0)/4) +
      (1+X^2) * (C (cubicTraceX q)*X + C (cubicTraceY q)) := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n := 4) (by omega)]
  apply Polynomial.funext
  intro x
  simp [circleHarmonic, circleHarmonicPair, cubicTraceX, cubicTraceY, Finset.sum_range_succ]
  <;> ring

def cubicAtQuarticShift (Q q : ℝ[X]) (u v : ℝ) : ℝ[X] :=
  q + C u * Q.derivative + C v * transverseQuarticDerivative Q

private theorem midpoint_cubic_rows (α β : ℝ) :
    (midpointQuarticRow α β).derivative = monomial 3 1 + monomial 1 (1-α) + monomial 0 β ∧
    transverseQuarticDerivative (midpointQuarticRow α β) =
      monomial 2 (1-α) + monomial 1 (3*β) + monomial 0 (1+2*α+α^2+β^2) := by
  constructor <;> apply Polynomial.funext <;> intro z <;>
    norm_num [transverseQuarticDerivative, midpointQuarticRow, roundQuarticRow, derivative_monomial,
      eval_monomial] <;> ring

private theorem midpoint_trace_shift (α β u v : ℝ) (q : ℝ[X]) :
    let T := cubicAtQuarticShift (midpointQuarticRow α β) q u v
    cubicTraceX T = cubicTraceX q + u*(1-α/4) + v*(3*β/4) ∧
      cubicTraceY T = cubicTraceY q + u*(3*β/4) + v*(1+(5*α + 3*(α^2+β^2))/4) := by
  intro T
  simp only [T, cubicTraceX, cubicTraceY, cubicAtQuarticShift, (midpoint_cubic_rows α β).1,
    (midpoint_cubic_rows α β).2, coeff_add, coeff_C_mul, coeff_monomial]
  constructor <;> norm_num <;> ring

private theorem midpoint_shift_degree (α β u v : ℝ) (q : ℝ[X]) (hd : q.natDegree ≤ 3) :
    (cubicAtQuarticShift (midpointQuarticRow α β) q u v).natDegree ≤ 3 := by
  rw [cubicAtQuarticShift, (midpoint_cubic_rows α β).1, (midpoint_cubic_rows α β).2]
  apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans _))
  · apply (natDegree_add_le ..).trans (max_le hd ((natDegree_C_mul_le ..).trans _))
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_monomial_le ..).trans (by decide)))
    exact (natDegree_add_le ..).trans (max_le (natDegree_monomial_le ..) ((natDegree_monomial_le ..).trans (by decide)))
  · apply (natDegree_add_le ..).trans (max_le _ ((natDegree_monomial_le ..).trans (by decide)))
    exact (natDegree_add_le ..).trans (max_le ((natDegree_monomial_le ..).trans (by decide))
      ((natDegree_monomial_le ..).trans (by decide)))

/-- The shift has uniformly bounded coordinates. All data used for this center have
order at least three, so changing the two affine slope coefficients preserves the center. -/
theorem midpoint_taylor_center {α β D : ℝ} (hgap : |α| + |β| ≤ 1/8) (hD : 0 ≤ D)
    (q : ℝ[X]) (hq : q.natDegree ≤ 3) (hc : ∀ i, |q.coeff i| ≤ D) :
    ∃ u v a b : ℝ, |u| ≤ 5*D ∧ |v| ≤ 5*D ∧
      cubicAtQuarticShift (midpointQuarticRow α β) q u v = circleHarmonic 3 a b := by
  let A := 1-α/4
  let B := 3*β/4
  let C₀ := 1+(5*α+3*(α^2+β^2))/4
  let Δ := A*C₀ - B^2
  have ha := abs_le.mp (by linarith only [hgap, abs_nonneg β] : |α| ≤ 1/8)
  have hb := abs_le.mp (by linarith only [hgap, abs_nonneg α] : |β| ≤ 1/8)
  have hα := mul_nonneg (by linarith only [ha.1] : 0 ≤ 1/8+α) (by linarith only [ha.2] : 0 ≤ 1/8-α)
  have hβ := mul_nonneg (by linarith only [hb.1] : 0 ≤ 1/8+β) (by linarith only [hb.2] : 0 ≤ 1/8-β)
  have hA : 3/4 ≤ A ∧ A ≤ 2 := by dsimp [A]; constructor <;> linarith only [ha.1,ha.2]
  have hB : |B| ≤ 1/4 := abs_le.mpr (by dsimp [B]; constructor <;> linarith only [hb.1,hb.2])
  have hC : 3/4 ≤ C₀ ∧ C₀ ≤ 2 := by
    dsimp [C₀]; constructor <;> nlinarith only [ha.1, ha.2, hα, hβ, sq_nonneg α, sq_nonneg β]
  have hAC := mul_le_mul hA.1 hC.1 (by norm_num) (by linarith only [hA.1])
  have hBsq := pow_le_pow_left₀ (abs_nonneg B) hB 2
  rw [sq_abs] at hBsq
  have hdet : 1/2 ≤ Δ := by dsimp [Δ]; linarith only [hAC, hBsq]
  have hΔ : 0 < Δ := by linarith only [hdet]
  let X₀ := cubicTraceX q
  let Y₀ := cubicTraceY q
  have hX : |X₀| ≤ D := by
    dsimp [X₀, cubicTraceX]
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp (hc 3)).1, (abs_le.mp (hc 3)).2,
      (abs_le.mp (hc 1)).1, (abs_le.mp (hc 1)).2])
  have hY : |Y₀| ≤ D := by
    dsimp [Y₀, cubicTraceY]
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp (hc 2)).1, (abs_le.mp (hc 2)).2,
      (abs_le.mp (hc 0)).1, (abs_le.mp (hc 0)).2])
  let u := (-C₀*X₀+B*Y₀)/Δ
  let v := (B*X₀-A*Y₀)/Δ
  have hbound {a b k l : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 1/4) (hk : |k| ≤ D) (hl : |l| ≤ D) :
      |(-a*k+b*l)/Δ| ≤ 5*D := by
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_neg]
    have h₁ := mul_le_mul ha hk (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hb hl (abs_nonneg _) (by norm_num)
    nlinarith only [h₁, h₂, hD, mul_le_mul_of_nonneg_right hdet hD]
  let T := cubicAtQuarticShift (midpointQuarticRow α β) q u v
  have H := midpoint_trace_shift α β u v q
  have Hx : cubicTraceX T = 0 := by
    rw [H.1]
    change X₀ + u*A + v*B = 0
    dsimp only [u,v]; field_simp [hΔ.ne']; dsimp [Δ]; ring
  have Hy : cubicTraceY T = 0 := by
    rw [H.2]
    change Y₀ + u*B + v*C₀ = 0
    dsimp only [u,v]; field_simp [hΔ.ne']; dsimp [Δ]; ring
  have hCa : |C₀| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hC.1] : 0 ≤ C₀)]
    exact hC.2
  have hAa : |A| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hA.1] : 0 ≤ A)]
    exact hA.2
  have hu : |u| ≤ 5*D := hbound hCa hB hX hY
  have hv : |v| ≤ 5*D := by
    change |(B*X₀-A*Y₀)/Δ| ≤ _
    rw [show B * X₀ - A * Y₀ = -A * Y₀ + B * X₀ by ring]
    exact hbound hAa hB hY hX
  refine ⟨u, v, (T.coeff 3 - T.coeff 1)/4, (T.coeff 2 - T.coeff 0)/4, hu, hv, ?_⟩
  simpa only [Hx, Hy, map_zero, zero_mul, add_zero, mul_zero] using
    cubic_trace_decomposition T (midpoint_shift_degree α β u v q hq)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
