import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives

/-! A real directional bound for a single homogeneous Taylor block gives
a complex bound on the planar unit bidisk. -/

noncomputable section
open Set Metric Complex Polynomial Finset Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_diagonal_taylor {n : ℕ} {f : (Fin n → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), (f (realSlice x)).im = 0)
    (k : ℕ) (v : Fin n → ℝ) : (p k (fun _ ↦ realSlice v)).im = 0 := by
  let L := realSliceMap n
  have H := hp.restrictScalars (𝕜 := ℝ)
  rw [←L.map_zero] at H
  obtain ⟨r,hr⟩ := H.compContinuousLinearMap (u := L)
  have he := (Complex.imCLM.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.congr
    (g := (0 : (Fin n → ℝ) → ℝ)) hf
  exact he.apply_eq_zero k v

theorem binaryRow_homogeneous {k : ℕ}
    (A : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ Fin 2 → ℂ) ℂ) (z : Fin 2 → ℂ) :
    A (fun _ ↦ z) = ∑ i ∈ range (k+1), (binaryRow (binaryTensorColumn A)).coeff i * (z 0^i*z 1^(k-i)) := by
  rw [binaryTensor_expansion]
  simp only [binaryRow,finsetSum_coeff,coeff_monomial,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have hs : firstMultiplicity s ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_of_le (firstMultiplicity_le s))
  simp [ite_mul,hs]

theorem real_binary_block_bound {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im = 0)
    {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ B)
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1) : ‖p k (fun _ ↦ z)‖ ≤ (k+1:ℕ)*(B*3^k) := by
  let q := binaryRow (binaryTensorColumn (p k))
  have hline (x : ℝ) (hx : |x| ≤ 1) : ‖q.eval (x : ℂ)‖ ≤ B := by
    let v : Fin 2 → ℝ := ![x,1]
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by
      intro i
      fin_cases i <;> simp [v,Real.norm_eq_abs,hx])
    have hv' : realSlice v = ![(x : ℂ),1] := by ext i; fin_cases i <;> simp [realSlice,v]
    have he := real_diagonal_taylor hp hf k v
    have hh : p k (fun _ ↦ realSlice v) = ((directionalCoeff p (realSlice v) k : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using he)
    rw [binaryRow_chart,←hv',hh,Complex.norm_real,Real.norm_eq_abs]
    exact hb v hv
  have hcoeff := circle_coefficient_bound q (M := B*3^k) (by positivity) (fun u hu ↦ by
    have H := scalar_interval_growth (binaryRow_degree _) hline u
    norm_num [hu] at H
    exact H)
  rw [binaryRow_homogeneous]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _i ∈ range (k+1), B*3^k := by
            apply sum_le_sum
            intro i _
            rw [norm_mul,norm_mul,norm_pow,norm_pow]
            apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (hcoeff i)
            exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z 0).trans hz))
              (by positivity) (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z 1).trans hz))
       _ = _ := by simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
