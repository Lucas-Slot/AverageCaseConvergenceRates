import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SharpSeparatedPlanarMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedHeightMean
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularMean

/-! The sharp polylogarithmic upper bound for the unconditioned and
Bombieri–Weyl normalized Kostlan means of the sphere SOS gap. -/

noncomputable section

open Set Filter MeasureTheory Real
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan OptimalConvergenceRates.AverageCase.OptimalBounds
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sharp_separated_height_bound (h d : ℕ) (hd : 2 ≤ d) {K c B D : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) (hD : 0 ≤ D) : SeparatedHeightBound (3+h) d K c B D := by
  obtain ⟨q,ε,T,p,hq,hqc,hε,hT,hradius⟩ := sharp_separated_height_at_radius h d hd hK hc hB hD
  obtain ⟨A,hA,hk⟩ := quarticShellTruncation_size h
  let T' := max 1 (T*(2*A)^p)
  refine ⟨q,T',0,p,p,hq,le_max_left ..,?_⟩
  intro P
  filter_upwards [(resolution_tendsto_zero P).eventually_le_const hε,eventually_abs_log_resolution P] with s hres hlog
  let r := resolution P s
  let k := quarticShellTruncation h r
  let l := orderLog s
  have hr : 0 < r := resolution_pos ..
  have hl : 1 ≤ l := one_le_orderLog _
  have hkl : (k+2:ℝ) ≤ (2*A)*l := (hk r).trans (by
    calc A*(1+|log r|) ≤ A*(2*l) := mul_le_mul_of_nonneg_left (by linarith only [hl,hlog]) hA.le
         _ = _ := by ring)
  have hcap : T*(k+2:ℝ)^p ≤ T'*l^p := by
    calc _ ≤ T*((2*A)*l)^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl _) (zero_le_one.trans hT)
         _ = (T*(2*A)^p)*l^p := by rw [mul_pow,mul_assoc]
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans hl) _)
  obtain ⟨V,S,N,hV,hN,hNV,hS,hmean⟩ := hradius hr hres
  exact ⟨q*r,V,S,N,by simp [r],(mul_le_mul_of_nonneg_right hqc hr.le),hV,hN,hNV.trans (exp_le_exp.mpr hcap),hS.trans hcap,
    hmean.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcap (pow_nonneg hr.le 32)))⟩

/-- A common polylogarithmic upper bound for the two actual expectations. -/
theorem kostlan_raw_and_normalized_meanGap_upper_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 := by
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d,hd⟩ := hev
  obtain ⟨A,L,hA,hannular⟩ := annular_upper_of_separated_height (k:=h) (d:=d) (by omega)
    (fun hK hc _ hB hY ↦ sharp_separated_height_bound h d (by omega) hK.le hc hB hY.le)
  rw [← show n=3+h+1 by omega,← show D=2*d by omega] at hannular
  obtain ⟨C,hC,s₀,h₀,H⟩ := means_upper_of_annular (by omega : 3 ≤ n) hA L hannular
  exact ⟨C,L,hC,s₀,h₀,H⟩

/-- Sharp upper bound for the mean sphere SOS gap under the raw Kostlan law. -/
theorem kostlan_meanGap_upper_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 := by
  obtain ⟨C,L,hC,s₀,h₀,H⟩ := kostlan_raw_and_normalized_meanGap_upper_thirtyTwo hn hD hev
  exact ⟨C,L,hC,s₀,h₀,fun s hs ↦ ⟨(H s hs).1,(H s hs).2.2.1⟩⟩

/-- Sharp upper bound for the mean sphere SOS gap after BW normalization. -/
theorem normalizedKostlan_meanGap_upper_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s) (law n D) ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 := by
  obtain ⟨C,L,hC,s₀,h₀,H⟩ := kostlan_raw_and_normalized_meanGap_upper_thirtyTwo hn hD hev
  exact ⟨C,L,hC,s₀,h₀,fun s hs ↦ ⟨(H s hs).2.1,(H s hs).2.2.2⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
