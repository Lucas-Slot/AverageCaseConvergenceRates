import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHighTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTaylorSeries

/-! The ordinary real Taylor coefficients at a planar stopping point and the physical
sixth-order remainder on an enlarged bidisk. The amplitude here is the original
amplitude of the objective, so the remainder on a disk of radius T costs T^6. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexJetCoeff (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (i j : ℕ) : ℝ :=
  (realBinaryRow p (i+j)).coeff i

theorem directionalCoeff_vertexJets (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (v : Fin 2 → ℝ) (k : ℕ) : directionalCoeff p (realSlice v) k =
      ∑ i ∈ range (k+1), (realBinaryRow p k).coeff i * (v 0)^i * (v 1)^(k-i) := by
  let c (s : Fin k → Fin 2) := (binaryTensorColumn (p k) s).re
  have he : directionalCoeff p (realSlice v) k =
      ∑ s, c s * (v 0)^firstMultiplicity s * (v 1)^(k-firstMultiplicity s) := by
    unfold directionalCoeff
    rw [binaryTensor_expansion]
    simp only [c,realSlice,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_assoc]
  rw [he]
  simp only [realBinaryRow,binaryRow,finsetSum_coeff,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  have hs : firstMultiplicity s ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_of_le (firstMultiplicity_le s))
  simp [coeff_monomial,hs,c]

def vertexSixthRemainder (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) : BidiskWiener :=
  T^4 • (tailTaylorPart p T - scaledTaylorTerm p T 5).1

theorem vertexSixthRemainder_bound (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8) :
    ‖vertexSixthRemainder p T‖ ≤ 8192*P.K/(P.L:ℝ)^2*T^6 := by
  have H := (le_max_left .. : ‖(tailTaylorPart p T-scaledTaylorTerm p T 5).1‖ ≤
    ‖tailTaylorPart p T-scaledTaylorTerm p T 5‖).trans (physical_high_tail P hp hT hTL)
  rw [vertexSixthRemainder,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ T^4)]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem vertex_physical_expansion (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {T : ℝ} (hT : 0 < T) (hTL : T/(P.L:ℝ) ≤ 1/8)
    (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ T) :
    P.f (realSlice v) = ∑ k ∈ range 6, ((directionalCoeff p (realSlice v) k : ℝ) : ℂ) +
      wienerEval (vertexSixthRemainder p T) ((v 0 : ℂ)/T,(v 1 : ℂ)/T) := by
  let u := T⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le),← div_eq_inv_mul]
    exact (div_le_one hT).mpr hv
  let z : ℂ × ℂ := (u 0,u 1)
  have hz : ‖z‖ ≤ 1 := max_le (by simpa [z] using (norm_le_pi_norm u 0).trans hu)
    (by simpa [z] using (norm_le_pi_norm u 1).trans hu)
  have hs : (T : ℂ) • realSlice u = realSlice v := by
    funext j
    simp [realSlice,u,hT.ne']
  have hz' : ((v 0 : ℂ)/T,(v 1 : ℂ)/T) = z := by
    ext1 <;> simp [z,u,div_eq_inv_mul]
  let e := (wienerCharacter z hz).comp (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair)
  let X := scaledTaylorTerm p T
  have ht (k : ℕ) : (T : ℂ)^4 * e (X k) = ((directionalCoeff p (realSlice v) k : ℝ) : ℂ) := by
    change (T : ℂ)^4 * wienerEval (scaledTaylorTerm p T k).1 (u 0,u 1) = _
    rw [scaledTaylorTerm_real _ _ _ u hz,hs,Complex.real_smul]
    push_cast
    field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hT.ne']
  have hh := real_taylor_reconstruction P hp hT hTL u hu
  change e (smallTaylorPart p T) + e (X 4) + e (tailTaylorPart p T) = _ at hh
  rw [hs] at hh
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have hTL' : T ≤ P.L := by have := (div_le_iff₀ hL).mp hTL; linarith
  have him := (Complex.nonneg_iff.mp (P.family.nonnegative v (hv.trans hTL'))).2
  have hreal : ((P.f (realSlice v)).re : ℂ) = P.f (realSlice v) := by
    apply Complex.ext
    · rfl
    · exact him
  have hex : P.f (realSlice v) = (T : ℂ)^4 * (e (smallTaylorPart p T)+e (X 4)+e (tailTaylorPart p T)) := by
    rw [hh,hreal,Complex.real_smul]
    push_cast
    field_simp [show (T : ℂ) ≠ 0 by exact_mod_cast hT.ne']
  have hlow : e (smallTaylorPart p T) = ∑ k ∈ range 4, e (X k) := by
    rw [smallTaylorPart,map_sum]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ e (X k)) _
  rw [hex,hlow,hz']
  simp only [← ht]
  change _ = _ + wienerCharacter z hz (T^4 • (tailTaylorPart p T-X 5).1)
  rw [map_smul,Complex.real_smul,Complex.ofReal_pow]
  change _ = _ + (T : ℂ)^4*e (tailTaylorPart p T-X 5)
  rw [map_sub]
  simp only [mul_add,mul_sum,sum_range_succ,sum_range_zero]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
