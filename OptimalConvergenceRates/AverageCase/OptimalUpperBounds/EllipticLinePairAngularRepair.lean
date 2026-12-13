import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLinePairReferenceRows

/-! Exact angular repair of the residual after a successful line-pair subtraction. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_linepair_angular_repair {P₀ D : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) :
    ∃ L ε R : ℝ, 1 ≤ L ∧ 0 < ε ∧ P₀ ≤ R ∧
      ∀ (T : TaylorParent 2) {q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt T.f q 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(T.L:ℝ)^2 ≤ D*τ^2 → T.K/(T.L:ℝ)^2 ≤ D*τ^2 →
      (∀ j, ‖(realBinaryRow q 5).coeff j‖ ≤ D*τ) →
      (∀ i : Fin 4, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff q (realSlice x) i| ≤ D) →
      (∀ j, ‖(realBinaryRow q 3).coeff j‖ ≤ D*τ) →
      ∀ n m : ℂ, ‖n‖=1 → ‖m‖=1 →
      (∀ i : Fin 5, |(realBinaryRow q 4).coeff i-(ellipticLinePairReference (L*τ) n m).coeff i| ≤ D*τ) →
      ∃ s ≤ 6, LocalSquareFactors T.f (P₀/4) 0 (R^4*(1296*(T.K+1))) s := by
  obtain ⟨B₀,hB₀,H⟩ := harmonic_angular_comparable
  let B := max B₀ 32
  let C₀ := 6*(1+2*B)
  let E := D+32*‖ellipticRotation‖*D
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hB : 0 ≤ B := le_max_of_le_right (by norm_num)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hE : D ≤ E := le_add_of_nonneg_right (by positivity)
  obtain ⟨R,L₀,ε₀,hR,hL₀,hε₀,repair⟩ := physical_elliptic_shell_perturbed hP hB (hD.trans hE)
    (by positivity : 0 ≤ 3240*D) hD₀.le (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  let L := 1+L₀
  let η := min (1/40) ((1/32)/(40*C₀))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hL₁ := zero_lt_one.trans_le hL
  let ε := min ε₀ (η/(D+16*L))
  refine ⟨L,ε,R,hL,lt_min hε₀ (div_pos hη (by positivity)),hR,?_⟩
  intro T q hq τ hτ hτε hrad htail h₅ hlow h₃ n m hn hm h₄
  let t := L*τ
  let Q := ellipticLinePairReference t n m
  let rows := ellipticLinePairRows q Q
  let s (i : Fin 4) := ‖circleEval (rows i)‖
  have ht : 0 ≤ t := mul_nonneg hL₁.le hτ.le
  have hδ : D*τ+16*t ≤ η := by
    have H := (le_div_iff₀ (by positivity : 0 < D+16*L)).mp (hτε.trans (min_le_right ..))
    dsimp only [t]; linarith only [H]
  have hδ₁ := hδ.trans (min_le_left ..)
  have ht₁ : t ≤ 1 := by linarith only [hδ₁,mul_nonneg hD₀.le hτ.le]
  obtain ⟨hd,hsize,hcoeff,hdrift⟩ := elliptic_linepair_reference ht hn hm
  change ‖circleEval (ellipticAngularDerivative 4 Q)‖=8*t at hsize
  change ∀ j, |(ellipticAngularDerivative 4 Q).coeff j| ≤ 256*t at hcoeff
  have hround (i : ℕ) : ‖(realBinaryRow q 4-roundQuarticRow).coeff i‖ ≤ D*τ+16*t := by
    by_cases hi : i<5
    · have h := h₄ ⟨i,hi⟩
      change |(realBinaryRow q 4).coeff i-Q.coeff i| ≤ _ at h
      rw [coeff_sub,Real.norm_eq_abs]
      exact (abs_sub_le _ (Q.coeff i) _).trans (add_le_add h (hdrift i))
    · have hi' : (realBinaryRow q 4).coeff i=0 := coeff_eq_zero_of_natDegree_lt ((binaryRow_degree _).trans_lt (by omega))
      have hiQ : Q.coeff i=0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
      rw [coeff_sub,hi',←hiQ,Real.norm_eq_abs]
      exact (hdrift i).trans (le_add_of_nonneg_left (mul_nonneg hD₀.le hτ.le))
  have hf := round_taylor_fourth (add_nonneg (mul_nonneg hD₀.le hτ.le) (by positivity)) hδ₁ hround
  have hclose : 40*(D*τ+16*t)*C₀ ≤ 1/32 := by
    have H := (le_div_iff₀ (by positivity : 0 < 40*C₀)).mp (hδ.trans (min_le_right ..))
    linarith only [H]
  have hrow₃ : rows 3 = ellipticAngularDerivative 4 Q := by rfl
  have hrow₂ : rows 2=0 := by rfl
  have hrow {i : Fin 4} (hi : i≠2) (hi' : i≠3) : rows i=ellipticTaylorRows q i := by
    simp [rows,ellipticLinePairRows,ellipticReferenceRows,hi,hi']
  refine repair T hq hτ (hτε.trans (min_le_left ..))
    (hrad.trans (mul_le_mul_of_nonneg_right hE (sq_nonneg _)))
    (htail.trans (mul_le_mul_of_nonneg_right hE (sq_nonneg _)))
    (fun j ↦ (h₅ j).trans (mul_le_mul_of_nonneg_right hE hτ.le))
    (fun i x hx ↦ (hlow i x hx).trans (le_self_pow₀ hD (by omega)))
    (fun x ↦ by linarith only [(hf.1 x).1])
    ((mul_le_mul_of_nonneg_right hf.2 hC₀.le).trans hclose) rows ?_ ?_ s ?_ (fun _ ↦ le_rfl) ?_ ?_
  · intro i
    by_cases hi : i=2
    · subst i; rw [hrow₂]; simp
    · simp only [rows,ellipticLinePairRows,if_neg hi]
      exact ellipticReferenceRows_degree q hd i
  · intro a ha
    apply (elliptic_linepair_rows_error q hd (mul_nonneg hD₀.le hτ.le) (mul_nonneg hD₀.le hτ.le) h₃ h₄ ha).trans
    have h₀ : 32*‖ellipticRotation‖*D ≤ E := le_add_of_nonneg_left hD₀.le
    have hmag : E ≤ E*a := le_mul_of_one_le_right (hD₀.le.trans hE) ha
    linarith only [mul_le_mul_of_nonneg_right (h₀.trans hmag) hτ.le]
  · intro i
    refine ⟨norm_nonneg _,?_⟩
    by_cases h : i=3
    · subst i; simp only [s,hrow₃,hsize]; linarith only [ht₁,hD]
    by_cases h' : i=2
    · subst i; simp [s,hrow₂,hD₀.le]
    · simp only [s,hrow h' h]
      exact angular_jet_ceiling hD₀.le i (hlow ⟨i.val+1,by omega⟩)
  · intro i j
    by_cases h : i=3
    · subst i; simp only [s,hrow₃,hsize]
      exact (hcoeff j).trans (by nlinarith only [mul_le_mul_of_nonneg_right (le_max_right B₀ 32) ht])
    by_cases h' : i=2
    · subst i; simp [s,hrow₂]
    · let i' : Fin 2 := ⟨i.val,by omega⟩
      obtain ⟨a,b,he⟩ := low_angular_harmonic i' (realBinaryRow q (i.val+1)) (binaryRow_degree _)
      change ellipticTaylorRows q i=ellipticAngularDerivative (i.val+1) (circleHarmonic (i.val+1) a b) at he
      simp only [s,hrow h' h,he]
      exact (H i a b j).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · refine ⟨3,?_⟩
    simp only [s,hrow₃,hsize]
    change L₀*τ < 8*((1+L₀)*τ)
    nlinarith only [hτ,mul_pos hL₀ hτ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
