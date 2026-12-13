import OptimalConvergenceRates.AverageCase.UpperBounds.SpectralWhitening
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorGoodEvent
import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorJetBounds

/-!
# Fixed-interval whitening of chart Taylor matrices

The chart Hessian at a local minimum is used as one constant whitening center.  Hessian
Lipschitz control then places the entire short Taylor-matrix family in a fixed spectral
interval, independently of the curvature scale.
-/

open Finset Matrix Set MeasureTheory
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem abs_dot_chartTaylorOperator_sub_half_center_le
    {d D : ℕ} (hd : 0 < d) (sign : ℝ) (G : Form (d + 1) D)
    (u z w : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hvariation : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖chartHessian sign G (u + s • z) - chartHessian sign G u‖ ≤
        L * ‖(u + s • z) - u‖) :
    |dot (chartTaylorOperator sign G u z w) w -
        (1 / 2 : ℝ) * dot (chartHessian sign G u w) w| ≤
      ((d : ℝ) * L * ‖z‖) * euclideanNorm w ^ 2 := by
  let c : ℝ := dot (chartHessian sign G u w) w
  let f : ℝ → ℝ := fun s ↦
    (1 - s) * dot (chartHessian sign G (u + s • z) w) w
  let g : ℝ → ℝ := fun s ↦ (1 - s) * c
  have hf : IntegrableOn f (Icc (0 : ℝ) 1) := by
    have hcont : Continuous f := by
      dsimp [f]
      have hline : Continuous (fun s : ℝ ↦ u + s • z) := by fun_prop
      have hH : Continuous
          (fun s : ℝ ↦ chartHessian sign G (u + s • z) w) :=
        ((continuous_chartHessian sign).comp
          (continuous_const.prodMk hline)).clm_apply continuous_const
      have hdot : Continuous
          (fun s : ℝ ↦ dot (chartHessian sign G (u + s • z) w) w) := by
        unfold dot
        exact continuous_finsetSum Finset.univ fun i _hi ↦
          ((continuous_apply i).comp hH).mul continuous_const
      exact (continuous_const.sub continuous_id).mul hdot
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hg : IntegrableOn g (Icc (0 : ℝ) 1) := by
    exact ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
      |>.integrableOn_compact isCompact_Icc
  have hcenterIntegral : ∫ s in Icc (0 : ℝ) 1, g s = (1 / 2 : ℝ) * c := by
    dsimp [g]
    rw [MeasureTheory.integral_mul_const, integral_one_sub_Icc]
  rw [dot_chartTaylorOperator]
  change |(∫ s in Icc (0 : ℝ) 1, f s) - (1 / 2 : ℝ) * c| ≤ _
  rw [← hcenterIntegral, ← integral_sub hf hg]
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ s in Icc (0 : ℝ) 1, f s - g s‖ ≤
        ((d : ℝ) * L * ‖z‖ * euclideanNorm w ^ 2) *
          volume.real (Icc (0 : ℝ) 1) := by
      apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
      intro s hs
      have hsabs : |s| ≤ 1 := by
        rw [abs_of_nonneg hs.1]
        exact hs.2
      have hone : |1 - s| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1]
      have hsegment : ‖(u + s • z) - u‖ ≤ ‖z‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg z) hsabs
      let A := chartHessian sign G (u + s • z) - chartHessian sign G u
      have hA : ‖A‖ ≤ L * ‖z‖ :=
        (hvariation s hs).trans (mul_le_mul_of_nonneg_left hsegment hL)
      have hquad :
          |dot (chartHessian sign G (u + s • z) w) w -
              dot (chartHessian sign G u w) w| ≤
            (d : ℝ) * (L * ‖z‖) * euclideanNorm w ^ 2 := by
        have hbase := abs_dot_continuousLinearMap_le_card_mul_opNorm hd A w
        have hdiff : dot (A w) w =
            dot (chartHessian sign G (u + s • z) w) w -
              dot (chartHessian sign G u w) w := by
          dsimp [A]
          change dot (fun i ↦ chartHessian sign G (u + s • z) w i -
            chartHessian sign G u w i) w = _
          unfold dot
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib]
        rw [hdiff] at hbase
        exact hbase.trans (by gcongr)
      dsimp [f, g, c]
      rw [show (1 - s) * dot (chartHessian sign G (u + s • z) w) w -
          (1 - s) * dot (chartHessian sign G u w) w =
        (1 - s) * (dot (chartHessian sign G (u + s • z) w) w -
          dot (chartHessian sign G u w) w) by ring]
      rw [abs_mul]
      calc
        |1 - s| * |dot (chartHessian sign G (u + s • z) w) w -
            dot (chartHessian sign G u w) w| ≤
            1 * ((d : ℝ) * (L * ‖z‖) * euclideanNorm w ^ 2) :=
          mul_le_mul hone hquad (abs_nonneg _) (by norm_num)
        _ = (d : ℝ) * L * ‖z‖ * euclideanNorm w ^ 2 := by ring
    _ = ((d : ℝ) * L * ‖z‖) * euclideanNorm w ^ 2 := by
      simp [Real.volume_Icc]

theorem dotProduct_self_eq_euclideanNorm_sq {d : ℕ} (w : Fin d → ℝ) :
    dotProduct w w = euclideanNorm w ^ 2 := by
  rw [euclideanNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i))]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem GoodAtScale.chartHessianMatrix_posDef_of_localMinimizer
    {d D : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t)
    {u : Fin d → ℝ} (hu : euclideanNorm u ≤ 1)
    (hx : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial) :
    (chartHessianMatrix sign G u).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (chartHessianMatrix_isHermitian sign G u)
  intro w hw
  have hlower :=
    hgood.chartHessian_quadratic_lower_of_localMinimizer hsign ht hu hx w
  have hself : 0 < dotProduct w w := by
    simpa only [star_trivial] using
      (dotProduct_self_star_pos_iff.mpr hw)
  rw [← chartHessianMatrix_mulVec] at hlower
  rw [← dotProduct_self_eq_euclideanNorm_sq] at hlower
  simpa [dot, dotProduct, mul_comm] using lt_of_lt_of_le
    (mul_pos ht hself) hlower

/-- The Taylor matrix whitened by the constant Hessian at its chart center. -/
def chartWhitenedTaylorMatrix {d D : ℕ} (sign : ℝ)
    (G : Form (d + 1) D) (u z : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  spectrallyWhitenedMatrix (chartHessianMatrix sign G u)
    (chartTaylorMatrix sign G u z)

theorem GoodAtScale.chartWhitenedTaylorMatrix_hasQuadraticBounds
    {d D : ℕ} (hd : 0 < d) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {G : Form (d + 1) D} {t L : ℝ}
    (hgood : GoodAtScale G t) (ht : 0 < t) (hL : 0 ≤ L)
    (u : Fin d → ℝ) (hu : euclideanNorm u ≤ 1)
    (hxu : stereographic sign u ∈ sphereLocalMinimizerSet G.toMvPolynomial)
    (z : Fin d → ℝ)
    (hvariation : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖chartHessian sign G (u + s • z) - chartHessian sign G u‖ ≤
        L * ‖(u + s • z) - u‖)
    (hclose : 8 * (d : ℝ) * L * ‖z‖ ≤ t) :
    Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z) := by
  let H := chartHessianMatrix sign G u
  let R := chartTaylorMatrix sign G u z
  have hHpos : H.PosDef := by
    exact hgood.chartHessianMatrix_posDef_of_localMinimizer hsign ht hu hxu
  have hHlower (w : Fin d → ℝ) :
      t * dotProduct w w ≤ dotProduct w (H.mulVec w) := by
    have h := hgood.chartHessian_quadratic_lower_of_localMinimizer
      hsign ht hu hxu w
    rw [← dotProduct_self_eq_euclideanNorm_sq] at h
    simpa [H, chartHessianMatrix_mulVec, dot, dotProduct, mul_comm] using h
  have hRherm : R.IsHermitian := chartTaylorMatrix_isHermitian sign G u z
  have hRclose (w : Fin d → ℝ) :
      |dotProduct w (R.mulVec w) -
          (1 / 2 : ℝ) * dotProduct w (H.mulVec w)| ≤
        ((d : ℝ) * L * ‖z‖) * dotProduct w w := by
    have h := abs_dot_chartTaylorOperator_sub_half_center_le
      hd sign G u z w hL hvariation
    rw [← dotProduct_self_eq_euclideanNorm_sq] at h
    simpa [H, R, chartTaylorMatrix_mulVec, chartHessianMatrix_mulVec,
      dot, dotProduct, mul_comm] using h
  have hscale : 2 * ((d : ℝ) * L * ‖z‖) ≤ (1 / 4 : ℝ) * t := by
    nlinarith
  have hfixed := spectrallyWhitenedMatrix_hasQuadraticBounds
    hHpos hHlower hRherm hRclose
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hL) (norm_nonneg z))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hscale
  change Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
    (spectrallyWhitenedMatrix H R)
  convert hfixed using 1 <;> norm_num

theorem Matrix.HasQuadraticBounds.abs_entry_le_hi
    {d : ℕ} {lo hi : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Matrix.HasQuadraticBounds lo hi A)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (i j : Fin d) :
    |A i j| ≤ hi := by
  let ei : Fin d → ℝ := Pi.single i 1
  let ej : Fin d → ℝ := Pi.single j 1
  have hunit (a : Fin d) :
      dotProduct (Pi.single a (1 : ℝ)) (Pi.single a 1) = 1 := by simp
  have hquad (a b : Fin d) :
      dotProduct (Pi.single a (1 : ℝ))
        (A.mulVec (Pi.single b 1)) = A a b := by simp
  have hii := hA.2 ei
  have hjj := hA.2 ej
  rw [show dotProduct ei ei = 1 by simpa [ei] using hunit i,
    show dotProduct ei (A.mulVec ei) = A i i by simpa [ei] using hquad i i] at hii
  rw [show dotProduct ej ej = 1 by simpa [ej] using hunit j,
    show dotProduct ej (A.mulVec ej) = A j j by simpa [ej] using hquad j j] at hjj
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg (hlo.trans (by simpa using hii.1))]
    simpa using hii.2
  · let ep := ei + ej
    let em := ei - ej
    have hp := hA.2 ep
    have hm := hA.2 em
    have hcross1 : dotProduct ei (A.mulVec ej) = A i j := by
      simpa [ei, ej] using hquad i j
    have hcross2 : dotProduct ej (A.mulVec ei) = A j i := by
      simpa [ei, ej] using hquad j i
    have hsymm : A j i = A i j := by
      have h := hA.1.apply j i
      simpa only [starRingEnd_apply, star_id_of_comm] using h.symm
    have hpnorm : dotProduct ep ep = 2 := by
      dsimp [ep]
      rw [add_dotProduct, dotProduct_add, dotProduct_add]
      have hzero1 : dotProduct ei ej = 0 := by simp [ei, ej, hij]
      have hzero2 : dotProduct ej ei = 0 := by simp [ei, ej, hij]
      rw [show dotProduct ei ei = 1 by simpa [ei] using hunit i,
        show dotProduct ej ej = 1 by simpa [ej] using hunit j, hzero1, hzero2]
      norm_num
    have hmnorm : dotProduct em em = 2 := by
      dsimp [em]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hzero1 : dotProduct ei ej = 0 := by simp [ei, ej, hij]
      have hzero2 : dotProduct ej ei = 0 := by simp [ei, ej, hij]
      rw [show dotProduct ei ei = 1 by simpa [ei] using hunit i,
        show dotProduct ej ej = 1 by simpa [ej] using hunit j, hzero1, hzero2]
      norm_num
    have hpquad :
        dotProduct ep (A.mulVec ep) = A i i + A j j + 2 * A i j := by
      dsimp [ep]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      rw [show dotProduct ei (A.mulVec ei) = A i i by simpa [ei] using hquad i i,
        show dotProduct ej (A.mulVec ej) = A j j by simpa [ej] using hquad j j,
        hcross1, hcross2, hsymm]
      ring
    have hmquad :
        dotProduct em (A.mulVec em) = A i i + A j j - 2 * A i j := by
      dsimp [em]
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      rw [show dotProduct ei (A.mulVec ei) = A i i by simpa [ei] using hquad i i,
        show dotProduct ej (A.mulVec ej) = A j j by simpa [ej] using hquad j j,
        hcross1, hcross2, hsymm]
      ring
    rw [hpnorm, hpquad] at hp
    rw [hmnorm, hmquad] at hm
    rw [abs_le]
    constructor <;> nlinarith

end OptimalConvergenceRates.AverageCase.UpperBounds
