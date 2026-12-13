import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealQuarticRootFrame

/-! Dyadic signed quartic charts. The leading amplitude and the width are powers of
two, and the shear representative belongs to the corresponding width grid. -/

noncomputable section

open Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Quartic := Fin 5 → ℝ

theorem quarticShear_add (q : Quartic) (s t : ℝ) :
    quarticShear (quarticShear q s) t = quarticShear q (s + t) := by
  ext i
  fin_cases i <;> simp [quarticShear, binaryQuarticValue] <;> ring

private def quarticSlotWidth (x A : ℝ) (k : ℕ) := (|x| / A) ^ (k : ℝ)⁻¹

private theorem quarticSlotWidth_pow (x : ℝ) {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : k ≠ 0) :
    quarticSlotWidth x A k ^ k = |x|/A := by
  unfold quarticSlotWidth
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hk', Real.rpow_one]

/-- At each positive floor, one dyadic amplitude, one dyadic width and one integer
shear grid point give a bounded normalized quartic. Away from the floor at least
one depressed coefficient occupies a fixed fraction of its available interval. -/
theorem signed_quartic_dyadic_bins (q : Quartic) (hpos : 0 < q 0)
    (floorWidth : ℝ → ℝ) (hfloor : ∀ A > 0, 0 < floorWidth A) :
    ∃ m n z : ℤ, let A := (2 : ℝ)^m
      let J := (2 : ℝ)^n
      let x := depressionShear q
      let b := J * z
      let c := quarticShear q x
      A ≤ q 0 ∧ q 0 < 2*A ∧ floorWidth A ≤ J ∧ |b-x| ≤ J ∧
        |(z : ℝ)| ≤ |x|/J + 1 ∧ c 1 = 0 ∧
        |c 2| ≤ A*J^2 ∧ |c 3| ≤ A*J^3 ∧ |c 4| ≤ A*J^4 ∧
        (J/2 < floorWidth A ∨ A*(J/2)^2 < |c 2| ∨ A*(J/2)^3 < |c 3| ∨ A*(J/2)^4 < |c 4|) ∧
        1 ≤ shearBinQuartic q A J b 0 ∧ shearBinQuartic q A J b 0 ≤ 2 ∧
        ‖shearBinQuartic q A J b‖ ≤ 24 := by
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow hpos (by norm_num : (1 : ℝ) < 2)
  let A := (2 : ℝ)^m
  have hA : 0 < A := by dsimp [A]; positivity
  have hlead : q 0 < 2*A := by
    change q 0 < 2 * (2 : ℝ)^m
    rw [mul_comm (2 : ℝ), ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hm'
  let x := depressionShear q
  let c := quarticShear q x
  let w (k : Fin 5) := quarticSlotWidth (c k) A k.val
  let L := max (floorWidth A) (max (w 2) (max (w 3) (w 4)))
  have hL : 0 < L := (hfloor _ hA).trans_le (le_max_left ..)
  obtain ⟨m', hm₁, hm₂⟩ := exists_mem_Ioc_zpow hL (by norm_num : (1 : ℝ) < 2)
  let J := (2 : ℝ)^(m'+1)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hLJ : L ≤ J := hm₂
  have hJL : J/2 < L := by
    simpa [J, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] using hm₁
  have hw (k : Fin 5) : 0 ≤ w k := Real.rpow_nonneg (by positivity) _
  have bound (k : Fin 5) (hne : k.val ≠ 0) (hk : w k ≤ J) : |c k| ≤ A * J^k.val := by
    have H := pow_le_pow_left₀ (hw k) hk k.val
    rw [show (w k)^k.val = |c k|/A from quarticSlotWidth_pow _ hA hne] at H
    simpa only [mul_comm _ A] using (div_le_iff₀ hA).mp H
  have lower (k : Fin 5) (hne : k.val ≠ 0) (hk : J/2 < w k) : A * (J/2)^k.val < |c k| := by
    have H := pow_lt_pow_left₀ hk (by positivity : 0 ≤ J/2) hne
    rw [show (w k)^k.val = |c k|/A from quarticSlotWidth_pow _ hA hne] at H
    simpa only [mul_comm _ A] using (lt_div_iff₀ hA).mp H
  have h₂ : |c 2| ≤ A*J^2 := bound 2 (by decide) (((le_max_left ..).trans (le_max_right ..)).trans hLJ)
  have h₃ : |c 3| ≤ A*J^3 := bound 3 (by decide)
    ((((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hLJ)
  have h₄ : |c 4| ≤ A*J^4 := bound 4 (by decide)
    ((((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans hLJ)
  have hsplit : J/2 < floorWidth A ∨ A*(J/2)^2 < |c 2| ∨ A*(J/2)^3 < |c 3| ∨ A*(J/2)^4 < |c 4| := by
    rcases lt_max_iff.mp hJL with hf | hh
    · exact Or.inl hf
    rcases lt_max_iff.mp hh with h | h
    · exact Or.inr (Or.inl (lower 2 (by decide) h))
    rcases lt_max_iff.mp h with h | h
    · exact Or.inr (Or.inr (Or.inl (lower 3 (by decide) h)))
    · exact Or.inr (Or.inr (Or.inr (lower 4 (by decide) h)))
  let z := ⌊x / J⌋
  let b := J * (z : ℝ)
  have hz : (z : ℝ) ≤ x / J := Int.floor_le _
  have hz' : x / J < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hb : |b-x| ≤ J := by
    have H := (le_div_iff₀ hJ).mp hz
    have H' := (div_lt_iff₀ hJ).mp hz'
    dsimp [b]
    exact abs_le.mpr ⟨by linarith, by nlinarith only [H, hJ.le]⟩
  have hzbound : |(z : ℝ)| ≤ |x|/J + 1 := by
    have L := neg_abs_le (x/J)
    have U := le_abs_self (x/J)
    rw [abs_div, abs_of_pos hJ] at L U
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc₁ := (quartic_depression q hpos).1
  have hsame : shearBinQuartic c A J (b-x) = shearBinQuartic q A J b := by
    unfold shearBinQuartic c
    rw [quarticShear_add, add_sub_cancel ..]
  have H := shearBinQuartic_bound c hA hJ ⟨hm, hlead.le⟩ hc₁ h₂ h₃ h₄ hb
  rw [hsame] at H
  exact ⟨m, m'+1, z, hm, hlead, (le_max_left ..).trans hLJ, hb, hzbound, hc₁, h₂, h₃, h₄, hsplit, H⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
