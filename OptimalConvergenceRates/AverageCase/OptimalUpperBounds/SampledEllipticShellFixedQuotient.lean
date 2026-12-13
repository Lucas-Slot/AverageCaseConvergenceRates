import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentModel

/-! # The uniform fixed-disk estimate for all real signed chords -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_model_quotient_fixed (a : ℝ) (H c T k v w : ℂ) {q b A : ℝ}
    (hb : 1≤b) (hA : 0≤A) (hv : ‖v‖≤b) (hw : ‖w‖=1) (hq : |q|≤b)
    (hH : ‖H‖≤A) (hc : ‖c‖≤A) (hT : ‖T‖≤A) (hk : ‖k‖≤A) :
    |ellipticModelQuotient a H c T k v w q-(q+2*(v*conj w).re)^2-2*(Complex.normSq v-a)| ≤
      A*(1+8*b+11*b^2) := by
  have hb₀ := zero_le_one.trans hb
  have hM (d : ℂ) (i j : ℕ) (hd : ‖d‖≤A) : |(d*v^i*w^j).re|≤A*b^i := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [norm_mul,norm_pow,hw,one_pow,mul_one]
    gcongr
  have h₂ : |(H*w^2).re|≤A := by simpa using hM H 0 2 hH
  have hc₂ : |(c*v*w^2).re|≤A*b := by simpa using hM c 1 2 hc
  have hc₃ : |(c*w^3).re|≤A := by simpa using hM c 0 3 hc
  have ht₁ : |(T*v).re|≤A*b := by simpa using hM T 1 0 hT
  have ht₂ : |(T*w).re|≤A := by simpa using hM T 0 1 hT
  have hr : |(v*conj w).re|≤b := (Complex.abs_re_le_norm _).trans (by simpa [norm_mul,hw] using hv)
  have he : |2*(v*conj w).re+q|≤3*b := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith only [hr,hq]
  have hk₂ := hM k 2 2 hk
  have hk₃ : |(k*v*w^3).re|≤A*b := by simpa using hM k 1 3 hk
  have hk₄ : |(k*w^4).re|≤A := by simpa using hM k 0 4 hk
  have hq₃ : |q*(c*w^3).re|≤b*A := by rw [abs_mul]; gcongr
  have hqt : |(2*(v*conj w).re+q)*(T*w).re|≤(3*b)*A := by rw [abs_mul]; gcongr
  have hqk : |q*(k*v*w^3).re|≤b*(A*b) := by rw [abs_mul]; gcongr
  have hqk' : |q^2*(k*w^4).re|≤b^2*A := by rw [abs_mul,abs_pow]; gcongr
  unfold ellipticModelQuotient
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₂, abs_le.mp hc₂, abs_le.mp hq₃,abs_le.mp ht₁,
    abs_le.mp hqt,abs_le.mp hk₂,abs_le.mp hqk,abs_le.mp hqk']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
