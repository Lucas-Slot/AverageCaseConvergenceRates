import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorWhitening

/-!
# Uniform scaled jets of whitened Taylor entries

The two constant inverse-square-root coefficients contribute one inverse curvature scale.
Every positive displacement derivative supplies at least one compensating power of the patch
scale, while the zeroth-order value is controlled by the fixed spectral interval.
-/

open Finset Matrix Set
open scoped BigOperators MatrixOrder

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

theorem inversePositiveSqrtMatrix_entry_product_scale_le
    {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hH : H.PosDef) (ht : 0 < t)
    (hlower : ∀ v : Fin d → ℝ,
      t * dotProduct v v ≤ dotProduct v (H.mulVec v))
    (i j k l : Fin d) :
    t * |inversePositiveSqrtMatrix H i j *
      inversePositiveSqrtMatrix H k l| ≤ 1 := by
  let W := inversePositiveSqrtMatrix H
  let ej : Fin d → ℝ := Pi.single j 1
  let el : Fin d → ℝ := Pi.single l 1
  let yj := W.mulVec ej
  let yl := W.mulVec el
  have hj := inversePositiveSqrtMatrix_quadratic_control hH hlower ej
  have hl := inversePositiveSqrtMatrix_quadratic_control hH hlower el
  have hej : dotProduct ej ej = 1 := by simp [ej]
  have hel : dotProduct el el = 1 := by simp [el]
  rw [hej] at hj
  rw [hel] at hl
  have hyjapply : yj i = W i j := by simp [yj, ej]
  have hyjcomp : (W i j) ^ 2 ≤ dotProduct yj yj := by
    rw [← hyjapply]
    unfold dotProduct
    simpa [pow_two] using
      Finset.single_le_sum (fun a _ha ↦ sq_nonneg (yj a)) (Finset.mem_univ i)
  have hylapply : yl k = W k l := by simp [yl, el]
  have hylcomp : (W k l) ^ 2 ≤ dotProduct yl yl := by
    rw [← hylapply]
    unfold dotProduct
    simpa [pow_two] using
      Finset.single_le_sum (fun a _ha ↦ sq_nonneg (yl a)) (Finset.mem_univ k)
  have hwi : t * (W i j) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hyjcomp ht.le).trans hj
  have hwk : t * (W k l) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hylcomp ht.le).trans hl
  have habsi : |W i j| ^ 2 = (W i j) ^ 2 := sq_abs _
  have habsk : |W k l| ^ 2 = (W k l) ^ 2 := sq_abs _
  have hdiff : 0 ≤ (|W i j| - |W k l|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  nlinarith [abs_nonneg (W i j), abs_nonneg (W k l)]

theorem chartWhitenedTaylorMatrix_apply
    {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) (i j : Fin d) :
    chartWhitenedTaylorMatrix sign G u z i j =
      2 * ∑ k : Fin d, ∑ l : Fin d,
        inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i *
          chartTaylorMatrix sign G u z k l *
          inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j := by
  simp only [chartWhitenedTaylorMatrix, spectrallyWhitenedMatrix,
    Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
    star_id_of_comm]
  simp only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem iteratedFDeriv_chartWhitenedTaylorMatrix_apply
    {d D m : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) (i j : Fin d) :
    iteratedFDeriv ℝ m
        (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) z =
      ∑ k : Fin d, ∑ l : Fin d,
        (2 * inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i *
          inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j) •
          iteratedFDeriv ℝ m
            (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z := by
  let W := inversePositiveSqrtMatrix (chartHessianMatrix sign G u)
  have hfun :
      (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) =
        fun w ↦ ∑ k : Fin d, ∑ l : Fin d,
          (2 * W k i * W l j) * chartTaylorMatrix sign G u w k l := by
    funext w
    rw [chartWhitenedTaylorMatrix_apply]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro l _hl
    ring
  rw [hfun]
  rw [iteratedFDeriv_fun_sum_apply]
  · apply Finset.sum_congr rfl
    intro k _hk
    rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro l _hl
      have hraw : ContDiffAt ℝ m
          (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z :=
        (contDiff_chartTaylorMatrix_entry_order sign G u k l m).contDiffAt
      simpa only [W, smul_eq_mul] using
        (iteratedFDeriv_const_smul_apply'
          (a := 2 * W k i * W l j) hraw)
    · intro l _hl
      simpa only [smul_eq_mul] using
        ((contDiff_chartTaylorMatrix_entry_order sign G u k l m).const_smul
          (2 * W k i * W l j)).contDiffAt
  · intro k _hk
    have hinner : ContDiff ℝ m (fun w : Fin d → ℝ ↦
        ∑ l : Fin d, (2 * W k i * W l j) *
          chartTaylorMatrix sign G u w k l) := by
      apply ContDiff.sum
      intro l _hl
      simpa only [smul_eq_mul] using
        (contDiff_chartTaylorMatrix_entry_order sign G u k l m).const_smul
          (2 * W k i * W l j)
    exact hinner.contDiffAt

theorem norm_iteratedFDeriv_chartWhitenedTaylorMatrix_mul_scale_le
    {d D q m : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) {t C : ℝ}
    (hH : (chartHessianMatrix sign G u).PosDef)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hlower : ∀ v : Fin d → ℝ,
      t * dotProduct v v ≤
        dotProduct v ((chartHessianMatrix sign G u).mulVec v))
    (hC : 0 ≤ C)
    (hraw : ∀ (k l : Fin d) (r : ℕ), r ≤ q →
      ‖iteratedFDeriv ℝ r
        (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ ≤ C)
    (hm : 1 ≤ m) (hmq : m ≤ q) (i j : Fin d) :
    ‖iteratedFDeriv ℝ m
        (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) z‖ *
      t ^ m ≤ 2 * (d : ℝ) ^ 2 * C := by
  classical
  rw [iteratedFDeriv_chartWhitenedTaylorMatrix_apply]
  calc
    ‖∑ k : Fin d, ∑ l : Fin d,
        (2 * inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i *
          inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j) •
          iteratedFDeriv ℝ m
            (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ * t ^ m
        ≤ (∑ k : Fin d, ∑ l : Fin d,
          ‖(2 * inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i *
            inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j) •
            iteratedFDeriv ℝ m
              (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖) * t ^ m := by
          exact mul_le_mul_of_nonneg_right
            ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun k _hk ↦ norm_sum_le _ _))
            (pow_nonneg ht.le m)
    _ = ∑ k : Fin d, ∑ l : Fin d,
          ‖(2 * inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i *
            inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j) •
            iteratedFDeriv ℝ m
              (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ * t ^ m := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _hk
          rw [Finset.sum_mul]
    _ ≤ ∑ _k : Fin d, ∑ _l : Fin d, 2 * C := by
          apply Finset.sum_le_sum
          intro k _hk
          apply Finset.sum_le_sum
          intro l _hl
          obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
          have hprod := inversePositiveSqrtMatrix_entry_product_scale_le
            hH ht hlower k i l j
          have hder := hraw k l (n + 1) hmq
          have hpow : t ^ n ≤ 1 := pow_le_one₀ ht.le ht1
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            pow_succ]
          calc
            2 * |inversePositiveSqrtMatrix (chartHessianMatrix sign G u) k i| *
                |inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j| *
                ‖iteratedFDeriv ℝ (n + 1)
                  (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ *
                (t ^ n * t)
                = 2 * (t * |inversePositiveSqrtMatrix
                    (chartHessianMatrix sign G u) k i *
                  inversePositiveSqrtMatrix (chartHessianMatrix sign G u) l j|) *
                  ‖iteratedFDeriv ℝ (n + 1)
                    (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ *
                  t ^ n := by rw [abs_mul]; ring
            _ ≤ 2 * 1 * C * 1 := by gcongr
            _ = 2 * C := by ring
    _ = 2 * (d : ℝ) ^ 2 * C := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

theorem contDiff_chartWhitenedTaylorMatrix_entry_order
    {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u : Fin d → ℝ) (i j : Fin d) (q : ℕ) :
    ContDiff ℝ q
      (fun z : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u z i j) := by
  let W := inversePositiveSqrtMatrix (chartHessianMatrix sign G u)
  rw [show (fun z : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u z i j) =
      fun z ↦ ∑ k : Fin d, ∑ l : Fin d,
        (2 * W k i * W l j) * chartTaylorMatrix sign G u z k l by
    funext z
    rw [chartWhitenedTaylorMatrix_apply]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro l _hl
    ring]
  apply ContDiff.sum
  intro k _hk
  apply ContDiff.sum
  intro l _hl
  simpa only [smul_eq_mul] using
    (contDiff_chartTaylorMatrix_entry_order sign G u k l q).const_smul
      (2 * W k i * W l j)

theorem chartWhitenedTaylorMatrix_entry_hasScaledJetBoundAt_of_bounds
    {d D q : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) {t C : ℝ}
    (hH : (chartHessianMatrix sign G u).PosDef)
    (ht : 0 < t) (ht1 : t ≤ 1)
    (hlower : ∀ v : Fin d → ℝ,
      t * dotProduct v v ≤
        dotProduct v ((chartHessianMatrix sign G u).mulVec v))
    (hC : 0 ≤ C)
    (hraw : ∀ (k l : Fin d) (r : ℕ), r ≤ q →
      ‖iteratedFDeriv ℝ r
        (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w k l) z‖ ≤ C)
    (hquad : Matrix.HasQuadraticBounds (3 / 4 : ℝ) (5 / 4 : ℝ)
      (chartWhitenedTaylorMatrix sign G u z))
    (i j : Fin d) :
    HasScaledJetBoundAt q t
      (max (5 / 4 : ℝ) (2 * (d : ℝ) ^ 2 * C))
      (fun w : Fin d → ℝ ↦ chartWhitenedTaylorMatrix sign G u w i j) z := by
  refine ⟨contDiff_chartWhitenedTaylorMatrix_entry_order sign G u i j q,
    ht, le_trans (by norm_num : (0 : ℝ) ≤ 5 / 4) (le_max_left _ _), ?_⟩
  intro r hr
  cases r with
  | zero =>
      rw [pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hquad.abs_entry_le_hi (by norm_num) (by norm_num) i j).trans
        (le_max_left _ _)
  | succ n =>
      exact (norm_iteratedFDeriv_chartWhitenedTaylorMatrix_mul_scale_le
        sign G u z hH ht ht1 hlower hC hraw (by omega) hr i j).trans
          (le_max_right _ _)

end OptimalConvergenceRates.AverageCase.UpperBounds
