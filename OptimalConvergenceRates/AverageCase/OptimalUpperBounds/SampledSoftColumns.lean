import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledParentFlag

/-! The two soft columns in a sampled box stay uniformly invertible in
the original soft coordinates. Their hard components are of order r/a
in each of the actual curvature widths. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem rectangularFrame_apply {n k : ℕ} (a : Fin n → Fin k → ℝ) (v : Fin k → ℂ) (i : Fin n) :
    rectangularFrame a v i = ∑ j, (a i j : ℂ) * v j := by
  simp [rectangularFrame,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem rectangularFrame_conj {n k : ℕ} (a : Fin n → Fin k → ℝ) (v : Fin k → ℂ) :
    rectangularFrame a (fun i ↦ conj (v i)) = fun i ↦ conj (rectangularFrame a v i) := by
  ext1 i
  simp [rectangularFrame_apply,map_sum,map_mul]

theorem sampled_soft_columns {h : ℕ} {P : StoppingInput (3+h)} {T : StoppingInput 2}
    {x : Fin (3+h) → ℝ} {W : RealFrame (3+h)} {c L A r s η : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) (hs' : s ≤ 1)
    (H : StoppedFlagAt P x W L A r s) (Hhard : HardBlockAt P T x W c)
    (hη : 0 ≤ η) (hη' : 2 * η ≤ 1/4)
    {u : PhysicalFlagSample h} (hu : u ∈ flagSamplingBox h η r s)
    (K : (FlagAxis h → ℝ) ≃ₗ[ℝ] (FlagAxis h → ℝ))
    (hK : ∀ j, K (Pi.single j 1) = (1/2 : ℝ) • Pi.single j 1 + u (some j)) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let σ := r/a
    let S := rectangularFrame (fun i j ↦ a * reindexFlag h (K (Pi.single (.inl j) 1)) i / d i)
    (∀ v i, ‖S v (flagAxisEquiv h (.inl i)) - (1/2 : ℂ) * v i‖ ≤ (1/4 : ℝ)*‖v‖) ∧
      ∀ v (i : Fin (3+h)), 2 ≤ i.val → ‖S v i‖ ≤ 2 * Real.sqrt A * σ * ‖v‖ := by
  intro a d σ S
  have ha : 0 < a := T.radius_pos
  have hσ : 0 ≤ σ := div_nonneg hr ha.le
  let C (i : Fin (3+h)) (j : Fin 2) := reindexFlag h (K (Pi.single (.inl j) 1)) i
  have hC (i : FlagAxis h) (j : Fin 2) : C (flagAxisEquiv h i) j =
      (if Sum.inl j = i then 1/2 else 0) + u (some (.inl j)) i := by
    change K (Pi.single (.inl j) 1) ((flagAxisEquiv h).symm (flagAxisEquiv h i)) = _
    rw [Equiv.symm_apply_apply,hK]
    by_cases hj : Sum.inl j = i <;> simp [Pi.single_apply, hj, eq_comm]
  have hcol (i : FlagAxis h) (j : Fin 2) :
      |u (some (.inl j)) i| ≤ η * columnWidth r s (.inl j) i := by
    have hh := hu (some (.inl j)) (mem_univ _)
    exact abs_le.mpr ⟨hh.1 i, hh.2 i⟩
  have hsoft (i : Fin 2) : (flagAxisEquiv h (.inl i)).val < 2 := i.isLt
  constructor
  · intro v i
    have H' := rectangularFrame_bound (fun (t j : Fin 2) ↦ u (some (.inl j)) (.inl t)) i v hη
      (fun j ↦ (hcol _ _).trans (mul_le_of_le_one_right hη (flag_column_widths hr hrs hs hs' _ _).2.1))
    have he : S v (flagAxisEquiv h (.inl i)) - (1/2 : ℂ) * v i =
        rectangularFrame (fun (t j : Fin 2) ↦ u (some (.inl j)) (.inl t)) v i := by
      change rectangularFrame (fun i j ↦ a * C i j / d i) v _ - _ = _
      rw [rectangularFrame_apply,rectangularFrame_apply]
      simp [d,parentWidth,hsoft,hC,ha.ne',add_mul,Finset.sum_add_distrib]
      fin_cases i <;> norm_num
    rw [he]
    exact H'.trans (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hη') (norm_nonneg _))
  · intro v i hi
    have hd := parent_sampling_displacements hc hA hr hrs hs' zero_le_one H Hhard
    have hw (j : Fin 2) : stopWeight r s i * |C i j| ≤ r := by
      obtain ⟨t,rfl⟩ := (flagAxisEquiv h).surjective i
      have hn : Sum.inl j ≠ t := by rintro rfl; exact (Nat.not_lt_of_ge hi) (hsoft j)
      rw [hC,if_neg hn,zero_add,flagAxis_stopWeight]
      have hη₁ : η ≤ 1 := by linarith
      have hb := (hcol t j).trans (mul_le_of_le_one_left (flag_column_widths hr hrs hs hs' _ _).1 hη₁)
      exact (mul_le_mul_of_nonneg_left hb (hr.trans (flag_translation_widths hr hrs hs hs' t).1)).trans
        (by simpa [axisWeight] using (flag_column_widths hr hrs hs hs' (.inl j) t).2.2)
    have hentry (j : Fin 2) : |a*C i j/d i| ≤ Real.sqrt A*σ := by
      simpa only [one_mul,mul_one] using hd.2.2 i (C i j) hi (by simpa using hw j)
    simpa only [Nat.cast_ofNat,mul_assoc] using
      rectangularFrame_bound (fun i j ↦ a*C i j/d i) i v (mul_nonneg (Real.sqrt_nonneg _) hσ) hentry

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
