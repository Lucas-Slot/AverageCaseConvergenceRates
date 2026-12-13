import OptimalConvergenceRates.AverageCase.UpperBounds.ChartSchurRows
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartHessianGrowth

/-!
# Uniform jets of fixed whitened coordinates

Only the Taylor matrix varies with the local displacement.  The square root of the
center Hessian is fixed, so the whitened coordinate map is linear.  This module gives
explicit coefficient and scaled-jet bounds for that linear map.
-/

open Finset Matrix Set
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem positiveSqrtMatrix_entry_sq_le_diagonal
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (i j : Fin d) :
    (positiveSqrtMatrix H i j) ^ 2 ≤ H j j := by
  let Q := positiveSqrtMatrix H
  have hQsymm (a b : Fin d) : Q a b = Q b a := by
    have h := positiveSqrtMatrix_isHermitian (H := H)
    have hab := h.apply a b
    simpa only [starRingEnd_apply, star_id_of_comm] using hab.symm
  have hdiag : H j j = ∑ k : Fin d, (Q k j) ^ 2 := by
    calc
      H j j = (Q * Q) j j := by rw [positiveSqrtMatrix_sq hH]
      _ = ∑ k : Fin d, Q j k * Q k j := by rw [Matrix.mul_apply]
      _ = ∑ k : Fin d, (Q k j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _hk
        rw [hQsymm]
        ring
  rw [hdiag]
  exact Finset.single_le_sum (fun k _hk ↦ sq_nonneg (Q k j))
    (Finset.mem_univ i)

theorem abs_positiveSqrtMatrix_entry_le_of_diagonal
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {K : ℝ}
    (hH : H.PosDef) (hK : 0 ≤ K) (hdiag : ∀ j : Fin d, H j j ≤ K)
    (i j : Fin d) :
    |positiveSqrtMatrix H i j| ≤ max 1 K := by
  have hsq := positiveSqrtMatrix_entry_sq_le_diagonal hH i j
  have hentrysq : (positiveSqrtMatrix H i j) ^ 2 ≤ K :=
    hsq.trans (hdiag j)
  have hmaxone : 1 ≤ max 1 K := le_max_left _ _
  have hmaxK : K ≤ max 1 K := le_max_right _ _
  have hmaxnonneg : 0 ≤ max 1 K := zero_le_one.trans hmaxone
  have habsnonneg : 0 ≤ |positiveSqrtMatrix H i j| := abs_nonneg _
  have habssq : |positiveSqrtMatrix H i j| ^ 2 ≤ K := by
    simpa only [sq_abs] using hentrysq
  by_cases hlarge : 1 ≤ K
  · have hKmax : K ≤ (max 1 K) ^ 2 := by
      have : max 1 K = K := max_eq_right hlarge
      rw [this]
      nlinarith
    nlinarith
  · have hKone : K < 1 := lt_of_not_ge hlarge
    have : |positiveSqrtMatrix H i j| ≤ 1 := by nlinarith
    exact this.trans hmaxone

theorem chartHessianMatrix_diagonal_le_norm
    {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) (j : Fin d) :
    chartHessianMatrix sign G u j j ≤ ‖chartHessian sign G u‖ := by
  let ej : Fin d → ℝ := Pi.single j 1
  have hcoord :
      |chartHessian sign G u ej j| ≤ ‖chartHessian sign G u ej‖ := by
    simpa [Real.norm_eq_abs] using
      (norm_le_pi_norm (chartHessian sign G u ej) j)
  have hej : ‖ej‖ = 1 := by simp [ej, Pi.norm_single]
  have happ := (chartHessian sign G u).le_opNorm ej
  rw [hej, mul_one] at happ
  rw [chartHessianMatrix_apply]
  exact (le_abs_self _).trans (hcoord.trans happ)

theorem iteratedFDeriv_continuousLinearMap_eq_zero_of_two_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) {m : ℕ} (hm : 2 ≤ m) :
    iteratedFDeriv ℝ m (fun y ↦ L y) x = 0 := by
  cases m with
  | zero => omega
  | succ m =>
      cases m with
      | zero => omega
      | succ n =>
          rw [iteratedFDeriv_succ_eq_comp_right]
          have hfderiv :
              (fun y : E ↦ fderiv ℝ (fun w : E ↦ L w) y) = fun _ ↦ L := by
            funext y
            exact L.fderiv
          rw [hfderiv, iteratedFDeriv_succ_const]
          exact (continuousMultilinearCurryRightEquiv' ℝ (n + 1) E F).symm.map_zero

theorem continuousLinearMap_hasScaledJetBoundAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M : ℝ} (L : E →L[ℝ] ℝ) (x : E)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hL : ‖L‖ ≤ M) (hx : ‖L x‖ ≤ M) :
    HasScaledJetBoundAt q t M (fun y ↦ L y) x := by
  have hM : 0 ≤ M := (norm_nonneg L).trans hL
  refine ⟨L.contDiff, ht, hM, ?_⟩
  intro m _hmq
  rcases m with _ | _ | n
  · simpa [norm_iteratedFDeriv_zero] using hx
  · rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
    calc
      ‖L‖ * t ≤ M * t := mul_le_mul_of_nonneg_right hL ht.le
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left ht1 hM
      _ = M := mul_one M
  · rw [iteratedFDeriv_continuousLinearMap_eq_zero_of_two_le L x (by omega)]
    simp [hM]

def spectralWhitenedCoordinateCLM {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin d,
    ((Real.sqrt 2)⁻¹ * positiveSqrtMatrix H i j) •
      (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)

@[simp] theorem spectralWhitenedCoordinateCLM_apply
    {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (z : Fin d → ℝ) :
    spectralWhitenedCoordinateCLM H i z = spectralWhitenedCoordinates H z i := by
  simp only [spectralWhitenedCoordinateCLM, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp only [spectralWhitenedCoordinates, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

theorem norm_spectralWhitenedCoordinateCLM_le
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {K : ℝ}
    (hH : H.PosDef) (hK : 0 ≤ K) (hdiag : ∀ j : Fin d, H j j ≤ K)
    (i : Fin d) :
    ‖spectralWhitenedCoordinateCLM H i‖ ≤
      (d : ℝ) * max 1 K := by
  have hsqrt : |(Real.sqrt 2)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 (by norm_num)))]
    exact (inv_le_one₀ (a := Real.sqrt 2)
      (Real.sqrt_pos.2 (by norm_num))).2
        (Real.one_le_sqrt.mpr (by norm_num))
  calc
    ‖spectralWhitenedCoordinateCLM H i‖
        ≤ ∑ j : Fin d,
          ‖((Real.sqrt 2)⁻¹ * positiveSqrtMatrix H i j) •
            (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)‖ := by
          exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, max 1 K := by
          apply Finset.sum_le_sum
          intro j _hj
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          calc
            |(Real.sqrt 2)⁻¹| * |positiveSqrtMatrix H i j| *
                ‖(ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)‖
                ≤ 1 * (max 1 K) * 1 := by
                  gcongr
                  · exact abs_positiveSqrtMatrix_entry_le_of_diagonal
                      hH hK hdiag i j
                  · exact QuarticConvergence.norm_continuousLinearMap_proj_le_one j
            _ = max 1 K := by ring
    _ = (d : ℝ) * max 1 K := by
          simp [Finset.sum_const, nsmul_eq_mul]

theorem spectralWhitenedCoordinate_hasScaledJetBoundAt
    {d q : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {K t : ℝ}
    (hH : H.PosDef) (hK : 0 ≤ K) (hdiag : ∀ j : Fin d, H j j ≤ K)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (z : Fin d → ℝ) (hz : ‖z‖ ≤ 1) (i : Fin d) :
    HasScaledJetBoundAt q t ((d : ℝ) * max 1 K)
      (fun w : Fin d → ℝ ↦ spectralWhitenedCoordinates H w i) z := by
  let L := spectralWhitenedCoordinateCLM H i
  let M : ℝ := (d : ℝ) * max 1 K
  have hL : ‖L‖ ≤ M := by
    exact norm_spectralWhitenedCoordinateCLM_le hH hK hdiag i
  have hx : ‖L z‖ ≤ M := by
    calc
      ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ M * 1 := mul_le_mul hL hz (norm_nonneg z)
        (le_trans (norm_nonneg L) hL)
      _ = M := mul_one M
  simpa only [L, M, spectralWhitenedCoordinateCLM_apply] using
    continuousLinearMap_hasScaledJetBoundAt L z ht ht1 hL hx

end OptimalConvergenceRates.AverageCase.UpperBounds
