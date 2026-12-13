import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HomogeneousWienerGradient
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryCoefficientControl

/-! Scale-normalized Taylor rows of an actual planar residual, in the
joint Wiener norm for value and gradient. -/

noncomputable section
open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def scaledTaylorTerm (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (k : ℕ) : WienerFlowState :=
  let q := realBinaryRow p k
  (T^k/T^4) • (homogeneousWiener k q,homogeneousGradient k q)

theorem scaledTaylorTerm_bound (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) {T : ℝ} (hT : 0 < T)
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, ‖(realBinaryRow p k).coeff i‖ ≤ B) :
    ‖scaledTaylorTerm p T k‖ ≤ (k+1:ℝ)^2*(T^k/T^4*B) := by
  obtain ⟨h₁,h₂⟩ := homogeneousWiener_estimate k (realBinaryRow p k) (binaryRow_degree _) hB hb
  have hn : ‖(homogeneousWiener k (realBinaryRow p k),homogeneousGradient k (realBinaryRow p k))‖ ≤ (k+1:ℝ)^2*B := by
    refine max_le (h₁.trans ?_) (h₂.trans ?_) <;> apply mul_le_mul_of_nonneg_right _ hB <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [scaledTaylorTerm,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ T^k/T^4)]
  exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq (by ring)

theorem scaledTaylorTerm_tail (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8) (j : ℕ) :
    ‖scaledTaylorTerm p T (j+5)‖ ≤ (1024*P.K*(T/P.L))*(1/2:ℝ)^j := by
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hK := P.bound_nonneg
  let k := j+5
  have hh := scaledTaylorTerm_bound p hT k (by positivity) (realBinaryRow_outer P hp k)
  have hc : (k+1:ℝ) ≤ 2^k := by exact_mod_cast k.lt_two_pow_self
  have hc' : (k+1:ℝ)^2 ≤ (4:ℝ)^k := by
    rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    exact pow_le_pow_left₀ (by positivity) hc _
  have he : T^k/T^4*(P.K*(P.L:ℝ)^4*(1/(P.L:ℝ))^k) = P.K*(T/P.L)^(j+1) := by
    dsimp [k]
    simp only [pow_add,div_pow,one_pow,pow_one]
    field_simp [hL.ne',hT.ne'] <;> ring
  rw [he] at hh
  apply hh.trans
  calc _ ≤ (4:ℝ)^k*(P.K*(T/P.L)^(j+1)) := mul_le_mul_of_nonneg_right hc' (by positivity)
       _ = (1024*P.K*(T/P.L))*(4*(T/P.L))^j := by dsimp [k]; rw [pow_add,pow_succ,mul_pow]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 4*(T/P.L) ≤ 1/2) _) (by positivity)

theorem scaledTaylorTerm_low {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} {B T : ℝ}
    (hB : 0 ≤ B) (hT : 0 < T) (hBT : B/T ≤ 1)
    (h : ∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ B^(4-i.val))
    (i : Fin 4) : ‖scaledTaylorTerm p T i‖ ≤ 432*(B/T) := by
  have hcoeff := realBinaryRow_inner (pow_nonneg hB _) (h i)
  apply (scaledTaylorTerm_bound p hT i (mul_nonneg (pow_nonneg hB _) (by positivity)) hcoeff).trans
  have he : T^i.val/T^4*(B^(4-i.val)*3^i.val) = (B/T)^(4-i.val)*3^i.val := by
    have hh : T^4=T^i.val*T^(4-i.val) := by rw [← pow_add]; congr 1; omega
    rw [hh,div_pow]
    field_simp
  rw [he]
  have hpow : (B/T)^(4-i.val) ≤ B/T := by
    simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hB hT.le) hBT (show 1 ≤ 4-i.val by omega)
  have hc : (i.val+1:ℝ)^2*3^i.val ≤ 432 := by fin_cases i <;> norm_num
  calc _ = ((i.val+1:ℝ)^2*3^i.val)*(B/T)^(4-i.val) := by ring
       _ ≤ _ := mul_le_mul hc hpow (by positivity) (by norm_num)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
