import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealBinaryAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryJetResponses

/-! Conversion from uniform directional Taylor bounds to the twelve actual
factorial-normalized Gaussian target rows at the origin. -/

noncomputable section
open Set Metric Complex Finset Filter
open scoped ENNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem homogeneous_taylor_derivative {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0) (k : ℕ) (v : Fin k → Fin n → ℂ) :
    iteratedFDeriv ℂ k f 0 v = iteratedFDeriv ℂ k (fun z ↦ p k (fun _ ↦ z)) 0 v := by
  let q : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun i ↦ if i=k then p i else 0
  have hrad : q.radius = ⊤ := q.radius_eq_top_of_eventually_eq_zero (by
    filter_upwards [eventually_gt_atTop k] with i hi
    simp [q,hi.ne'])
  have hq : HasFPowerSeriesOnBall (fun z ↦ p k (fun _ ↦ z)) q 0 ⊤ := by
    refine ⟨hrad.ge,by simp,?_⟩
    intro z _
    have H := hasSum_single (f := fun i ↦ q i (fun _ ↦ z)) k (fun i hi ↦ by simp [q,hi])
    simpa [q] using H
  obtain ⟨r,hr⟩ := hp
  rw [hr.iteratedFDeriv_eq_sum_of_completeSpace,hq.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [q]

theorem target_coefficient_rows {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im=0)
    {D : ℝ} (hD : 0 ≤ D) (hb : ∀ (i : Fin 5) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ D)
    (i : Fin 12) : |(binaryComplexRow i f 0).re| ≤ 16^4*(5*81*D) := by
  let l := binaryJetAxes i
  let k := l.length
  have hk : k ≤ 4 := binaryJetAxes_length i
  let g (z : Fin 2 → ℂ) := p k (fun _ ↦ z)
  have hg (z : Fin 2 → ℂ) : AnalyticAt ℂ g z := by
    have e : g = fun u ↦ ∑ s, binaryTensorColumn (p k) s * (u 0^firstMultiplicity s*u 1^(k-firstMultiplicity s)) :=
      funext (binaryTensor_expansion (p k))
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun s _ ↦ analyticAt_const.mul
      ((((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _).mul
        (((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _))
  have hsup (z : Fin 2 → ℂ) (hz : z ∈ ball 0 1) : ‖g z‖ ≤ 5*81*D := by
    have H := real_binary_block_bound hp hf hD (hb ⟨k,by omega⟩) z (mem_ball_zero_iff.mp hz).le
    have h₁ : ((k+1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show k+1 ≤ 5 by omega)
    have h₂ : (3:ℝ)^k ≤ 81 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans_eq (by norm_num)
    exact H.trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ hD) (by positivity) (by norm_num)).trans_eq (by ring))
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  let u (j : Fin k) := realSlice (Pi.single (l.get j) (1 : ℝ))
  have hu (j : Fin k) : ‖u j‖ ≤ 1 := (norm_realSlice_le _).trans (by simp [Pi.norm_single])
  have he := homogeneous_taylor_derivative hp k u
  change |(iteratedFDeriv ℂ k f 0 u / (binaryJetFactorial i : ℂ)).re| ≤ _
  rw [he,Complex.div_ofReal_re,abs_div,abs_of_pos (zero_lt_one.trans_le (binaryJetFactorial_one_le i))]
  have hh := chart_iteratedFDeriv_bound (by norm_num : (0:ℝ) < 1/8) (fun z _ ↦ hg z) hsup k
    (mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith : ‖(0 : Fin 2 → ℂ)‖ < 1-(k:ℝ)*(1/8)))
  apply (div_le_self (abs_nonneg _) (binaryJetFactorial_one_le i)).trans
  apply (abs_re_le_norm _).trans
  apply ((iteratedFDeriv ℂ k g 0).le_opNorm _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hu j))).trans
  apply hh.trans
  norm_num only [one_div, div_inv_eq_mul, show (2:ℝ)*8=16 by norm_num]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) hk).trans_eq (by norm_num)) (by positivity)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
