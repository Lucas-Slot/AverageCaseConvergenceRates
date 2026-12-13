import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLocalizedRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHighTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! Reconstruction and coefficient bounds for localized repair on an actual Taylor
parent at an arbitrary fixed isotropic scale. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticScaledRow (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (S : ℝ) (k : ℕ) :
    Polynomial ℝ := (S^k/S^4) • realBinaryRow p k

theorem ellipticScaledRow_degree (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (S : ℝ) (k : ℕ) :
    (ellipticScaledRow p S k).natDegree ≤ k :=
  (Polynomial.natDegree_smul_le ..).trans (binaryRow_degree _)

theorem ellipticScaledRow_wiener (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (S : ℝ) (k : ℕ) :
    homogeneousWiener k (ellipticScaledRow p S k) = (scaledTaylorTerm p S k).1 := by
  rw [ellipticScaledRow,map_smul]
  rfl

theorem ellipticScaledRow_direction (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (S : ℝ) {k : ℕ} (hk : k ≤ 4) (x : Fin 2 → ℝ) :
    MvPolynomial.eval x (ellipticRow k (ellipticScaledRow p S k)) =
      (S^k/S^4)*directionalCoeff p (realSlice x) k := by
  rw [ellipticRow,← quarticAtPoint_eval,ellipticScaledRow,map_smul,map_smul,smul_eq_mul]
  congr 1
  rw [realBinaryRow,binaryRow,map_sum,map_sum]
  simp only [homogeneousWiener_monomial,map_smul,smul_eq_mul,directionalCoeff,
    binaryTensor_expansion,Complex.re_sum]
  apply sum_congr rfl
  intro s _
  have hs := firstMultiplicity_le s
  rw [quarticAtPoint_monomial _ _ (by dsimp; omega)]
  simp only [realSlice,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem ellipticScaledRow_bound (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {S D : ℝ} (hS : 0 < S) (hD : 0 ≤ D) (k : ℕ)
    (hb : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) k| ≤ D) :
    ‖homogeneousWiener k (ellipticScaledRow p S k)‖ ≤
      (k+1:ℝ)^2*(S^k/S^4*(D*3^k)) := by
  rw [ellipticScaledRow_wiener]
  exact (le_max_left .. : ‖(scaledTaylorTerm p S k).1‖ ≤ ‖scaledTaylorTerm p S k‖).trans
    (scaledTaylorTerm_bound p hS k (by positivity) (realBinaryRow_inner hD hb))

theorem TaylorParent.elliptic_tail_low (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {S : ℝ}
    (hS : 0 < S) (hSL : S/(P.L:ℝ) ≤ 1/8) : wienerLow (tailTaylorPart p S).1=0 := by
  let L := wienerLow.comp (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair)
  change L (∑' j, scaledTaylorTerm p S (j+5))=0
  rw [L.map_tsum (tailTaylorPart_estimate P hp hS hSL).1.of_norm]
  have hz (j : ℕ) : L (scaledTaylorTerm p S (j+5)) = 0 := by
    let k := j+5
    change wienerLow ((S^k/S^4) • homogeneousWiener k (realBinaryRow p k)) = 0
    rw [map_smul,homogeneousWiener_sum,map_sum]
    apply smul_eq_zero_of_right
    apply sum_eq_zero
    intro i hi
    have hik := (Polynomial.le_natDegree_of_mem_supp _ hi).trans (binaryRow_degree _)
    have he : ¬ i+(k-i) ≤ 4 := by dsimp [k] at *; omega
    simp [map_smul,wienerLow,wienerLowColumn,he]
  simp only [hz,tsum_zero]

/-- The measured physical quintic controls the first term. The remaining analytic
tail costs the inverse parent radius squared. -/
theorem TaylorParent.elliptic_tail_bound (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    {S D τ : ℝ} (hS : 0 < S) (hSL : S/(P.L:ℝ) ≤ 1/8) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (h₆ : P.K*(S/(P.L:ℝ))^2 ≤ D*τ)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ/S) :
    ‖(tailTaylorPart p S).1‖ ≤ 17000*D*τ := by
  let v := scaledTaylorTerm p S 5
  let w := tailTaylorPart p S
  have H := ellipticScaledRow_bound p hS (show 0 ≤ D*τ/S by positivity) 5 h₅
  rw [ellipticScaledRow_wiener] at H
  have H' : ‖v.1‖ ≤ 8748*D*τ := by
    refine H.trans_eq ?_
    norm_num
    field_simp
    <;> ring
  have hdiff : ‖(w-v).1‖ ≤ 8192*D*τ :=
    (le_max_left .. : ‖(w-v).1‖ ≤ ‖w-v‖).trans ((physical_high_tail P hp hS hSL).trans
      (by linarith only [h₆]))
  have he : w.1 = (w-v).1+v.1 := by change w.1 = w.1-v.1+v.1; abel
  change ‖w.1‖ ≤ _
  rw [he]
  linarith only [norm_add_le (w-v).1 v.1,hdiff,H',mul_nonneg hD hτ]

/-- The identity on the closed real unit bidisk for all five true Taylor rows. -/
theorem TaylorParent.elliptic_taylor_expansion (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {S : ℝ}
    (hS : 0 < S) (hSL : S/(P.L:ℝ) ≤ 1/8)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) :
    ((S^4)⁻¹:ℂ)*P.f ((S:ℂ) • realSlice x) =
      (((P.f 0).re/S^4+MvPolynomial.eval x (ellipticRow 1 (ellipticScaledRow p S 1))+
        MvPolynomial.eval x (ellipticRow 2 (ellipticScaledRow p S 2))+
        MvPolynomial.eval x (ellipticRow 3 (ellipticScaledRow p S 3))+
        MvPolynomial.eval x (ellipticRow 4 (ellipticScaledRow p S 4)):ℝ):ℂ) +
        wienerEval (tailTaylorPart p S).1 ((x 0:ℂ),(x 1:ℂ)) := by
  let z : ℂ × ℂ := ((x 0:ℂ),(x 1:ℂ))
  have hz : ‖z‖ ≤ 1 := max_le (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 0).trans hx)
    (by simpa only [z,Complex.norm_real] using (norm_le_pi_norm x 1).trans hx)
  let e := (wienerCharacter z hz).comp (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair)
  let v := scaledTaylorTerm p S
  have he (k : ℕ) : e (v k) = (((S^k/S^4)*directionalCoeff p (realSlice x) k:ℝ):ℂ) := by
    change wienerEval (scaledTaylorTerm p S k).1 z = _
    rw [scaledTaylorTerm_real p S k x hz,directionalCoeff_smul,Complex.real_smul]
    push_cast
    ring
  have hh := real_taylor_reconstruction P hp hS hSL x hx
  change e (∑ i : Fin 4, v i) + e (v 4) + wienerEval (tailTaylorPart p S).1 z = _ at hh
  rw [map_sum,Fin.sum_univ_four] at hh
  simp only [he,Fin.val_zero,Fin.val_one,Fin.isValue] at hh
  have h₀ : directionalCoeff p (realSlice x) 0=(P.f 0).re := congrArg Complex.re (hp.coeff_zero _)
  have hsx : (S:ℂ) • realSlice x=realSlice (S • x) := by ext i; simp [realSlice]
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  have hsL : S ≤ P.L := by have H := (div_le_iff₀ hL).mp hSL; linarith only [H,hL]
  have hreal := (Complex.nonneg_iff.mp (P.family.nonnegative (S • x) (by
    rw [norm_smul,Real.norm_of_nonneg hS.le]; exact (mul_le_of_le_one_right hS.le hx).trans hsL))).2
  change 0 = (P.f (realSlice (S • x))).im at hreal
  have hc : ((P.f ((S:ℂ) • realSlice x)).re:ℂ)=P.f ((S:ℂ) • realSlice x) := by
    rw [hsx]
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using hreal)
  rw [Complex.real_smul,hc] at hh
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv]
  rw [← hh]
  rw [ellipticScaledRow_direction _ _ (by decide : 1 ≤ 4),ellipticScaledRow_direction _ _ (by decide : 2 ≤ 4),
    ellipticScaledRow_direction _ _ (by decide : 3 ≤ 4),ellipticScaledRow_direction _ _ (by decide : 4 ≤ 4)]
  change _ = _ + wienerEval (tailTaylorPart p S).1 z
  congr 1
  simp [h₀]
  <;> push_cast <;> ring

theorem TaylorParent.elliptic_stationary_expansion (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) {S : ℝ}
    (hS : 0 < S) (hSL : S/(P.L : ℝ) ≤ 1/8)
    (hstation : ∀ x : Fin 2 → ℝ, directionalCoeff p (realSlice x) 1 = 0)
    (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) :
    ((S^4)⁻¹ : ℂ)*P.f ((S : ℂ) • realSlice x) =
      (((P.f 0).re/S^4+MvPolynomial.eval x (ellipticRow 2 (ellipticScaledRow p S 2))+
        MvPolynomial.eval x (ellipticRow 3 (ellipticScaledRow p S 3))+
        MvPolynomial.eval x (ellipticRow 4 (ellipticScaledRow p S 4)) : ℝ) : ℂ) +
        wienerEval (tailTaylorPart p S).1 ((x 0 : ℂ),(x 1 : ℂ)) := by
  simpa only [ellipticScaledRow_direction p S (by decide : 1 ≤ 4),hstation x,mul_zero,add_zero] using
    P.elliptic_taylor_expansion hp hS hSL x hx

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
