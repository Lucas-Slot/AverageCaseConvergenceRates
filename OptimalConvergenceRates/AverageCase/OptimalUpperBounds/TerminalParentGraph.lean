import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedParentCoordinates

/-! The terminal surface in the actual hard-metric parent chart.
Its two soft coordinates have linear growth and all hard coordinates
have quadratic growth, uniformly in the curvature scales of the path. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem parentChartMap_undo_widths {n : ℕ} {W V : RealFrame n} {δ : ℝ} (hδ : 0 < δ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hcol : ∀ i, frameColumn V i = d i • frameColumn W i) (w : Fin n → ℂ) :
    parentChartMap δ V (fun i ↦ w i / ((d i * δ : ℝ) : ℂ)) = complexFrame W w := by
  ext1 i
  change (δ : ℂ) * complexFrame V _ i = _
  rw [complexFrame_apply,complexFrame_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh := congrFun (hcol j) i
  change V (Pi.single j 1) i = d j * W (Pi.single j 1) i at hh
  rw [hh]
  push_cast
  field_simp [hδ.ne', (hd j).ne']

theorem terminal_parent_graph {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} {W V : RealFrame n} {c q J δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hq : q ≤ 1) (hJ : 0 ≤ J) (H : TerminalGraphAt P T x W q J) (Hb : HardBlockAt P T x W c)
    (hcol : ∀ i, frameColumn V i =
      parentWidth (T.L : ℝ) (fun j ↦ frameJet P x W (secondAxes j j)) i • frameColumn W i) :
    let a : ℝ := T.L
    ∃ Z : (Fin 2 → ℂ) → (Fin n → ℂ),
      (∀ u, ‖u‖ ≤ q → AnalyticAt ℂ Z u ∧ ‖Z u‖ ≤ (J / δ) * ‖u‖ ∧
        ∀ i : Fin n, 2 ≤ i.val → ‖Z u i‖ ≤ (J / δ) * ‖u‖ ^ 2) ∧
      ∀ u : Fin 2 → ℝ, ‖u‖ ≤ q → (∃ w, Z (realSlice u) = realSlice w) ∧
        parentChart P a δ x V (Z (realSlice u)) = ((a ^ 4)⁻¹ : ℝ) • T.f (realSlice (a • u)) := by
  intro a
  obtain ⟨Q,hQ,hR⟩ := H
  let b (i : Fin n) := frameJet P x W (secondAxes i i)
  let d := parentWidth a b
  have ha : 0 < a := T.radius_pos
  have hη : 0 < (3/4 : ℝ)*c := by positivity
  have hd (i : Fin n) : 0 < d i := (parentWidth_estimates ha hη b Hb.diagonal i).1
  let Z (u : Fin 2 → ℂ) (i : Fin n) := Q ((a : ℂ) • u) i / ((d i * δ : ℝ) : ℂ)
  have hnorm (u : Fin 2 → ℂ) : ‖(a : ℂ) • u‖ = a * ‖u‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  have hdom {u : Fin 2 → ℂ} (hu : ‖u‖ ≤ q) : ‖(a : ℂ) • u‖ ≤ q * (T.L : ℝ) := by
    rw [hnorm,mul_comm q]
    exact mul_le_mul_of_nonneg_left hu ha.le
  have hZi (u : Fin 2 → ℂ) (i : Fin n) :
      ‖Z u i‖ = ‖Q ((a : ℂ) • u) i‖ / (d i * δ) := by
    dsimp only [Z]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (hd i).le hδ.le)]
  have hard {u : Fin 2 → ℂ} (hu : ‖u‖ ≤ q) (i : Fin n) (hi : 2 ≤ i.val) :
      ‖Z u i‖ ≤ (J / δ) * ‖u‖ ^ 2 := by
    have hh := (hQ _ (hdom hu)).2.2 i hi
    have hb : 0 < b i := (mul_pos hη (sq_pos_of_pos ha)).trans_le (Hb.diagonal i hi)
    change Real.sqrt |b i| * _ ≤ _ at hh
    rw [abs_of_pos hb,hnorm] at hh
    rw [hZi,div_le_iff₀ (mul_pos (hd i) hδ)]
    change _ ≤ (J / δ) * ‖u‖ ^ 2 * (parentWidth a b i * δ)
    rw [parentWidth,if_neg (by omega : ¬ i.val < 2)]
    calc _ ≤ J * (a * ‖u‖) ^ 2 / Real.sqrt (b i) :=
           (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr (by rw [mul_comm]; exact hh)
         _ = _ := by field_simp <;> ring
  refine ⟨Z, ?_, ?_⟩
  · intro u hu
    have hh := hQ _ (hdom hu)
    refine ⟨?_, ?_, hard hu⟩
    · apply analyticAt_pi_iff.mpr
      intro i
      exact (((ContinuousLinearMap.proj (R := ℂ) i).analyticAt _).comp
        (hh.1.comp ((analyticAt_const (v := (a : ℂ))).smul analyticAt_id))).div_const
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hJ hδ.le) (norm_nonneg _))).mpr
      intro i
      by_cases hi : i.val < 2
      · rw [hZi,div_le_iff₀ (mul_pos (hd i) hδ)]
        have hh' := (norm_le_pi_norm (Q ((a : ℂ) • u)) i).trans hh.2.1
        rw [hnorm] at hh'
        apply hh'.trans_eq
        rw [show d i = a from if_pos hi]
        field_simp <;> ring
      · apply (hard hu i (by omega)).trans (mul_le_mul_of_nonneg_left _ (div_nonneg hJ hδ.le))
        exact sq_le (norm_nonneg _) (hu.trans hq)
  · intro u hu
    have hū : ‖a • u‖ ≤ q * (T.L : ℝ) := by
      rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm q]
      exact mul_le_mul_of_nonneg_left hu ha.le
    obtain ⟨w,hw,hf⟩ := hR _ hū
    have hs : (a : ℂ) • realSlice u = realSlice (a • u) := by ext i; simp [realSlice,smul_eq_mul]
    refine ⟨⟨fun i ↦ w i / (d i * δ), ?_⟩, ?_⟩
    · ext i
      simp only [Z,hs,hw,realSlice,Complex.ofReal_div]
    · rw [parentChart,parentChartMap_undo_widths hδ hd hcol,hs,hw,complexFrame_real]
      have hsum : realSlice x + realSlice (W w) = realSlice (x + W w) := by ext i; simp [realSlice]
      rw [hsum,hf]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
