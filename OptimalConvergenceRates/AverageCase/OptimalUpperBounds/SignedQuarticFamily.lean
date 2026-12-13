import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiniteQuarticNeighborhoods
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticDyadicBins

/-! Compact coefficient space for normalized signed quartics above the width floor. -/

noncomputable section

open Set Metric Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Quartic := Fin 5 → ℝ

/-- At least one of the last three depressed coefficients survives normalization. -/
def depressedQuarticFamily : Set Quartic :=
  {q | ‖q‖ ≤ 2 ∧ 1 ≤ q 0 ∧ q 0 ≤ 2 ∧ q 1 = 0 ∧
    1/16 ≤ max |q 2| (max |q 3| |q 4|)}

def signedQuarticFamily : Set Quartic :=
  (fun w : Quartic × ℝ ↦ quarticShear w.1 w.2) '' (depressedQuarticFamily ×ˢ Icc (-1) 1)

theorem isCompact_depressedQuarticFamily : IsCompact depressedQuarticFamily := by
  have hc : IsClosed depressedQuarticFamily := by
    apply (isClosed_le continuous_norm continuous_const).inter
    apply (isClosed_le continuous_const (continuous_apply 0)).inter
    apply (isClosed_le (continuous_apply 0) continuous_const).inter
    apply (isClosed_eq (continuous_apply 1) continuous_const).inter
    exact isClosed_le continuous_const (((continuous_apply 2).abs).max
      (((continuous_apply 3).abs).max (continuous_apply 4).abs))
  apply (isCompact_closedBall (0 : Quartic) 2).of_isClosed_subset hc
  exact fun q hq ↦ mem_closedBall_zero_iff.mpr hq.1

theorem isCompact_signedQuarticFamily : IsCompact signedQuarticFamily := by
  apply (isCompact_depressedQuarticFamily.prod isCompact_Icc).image
  apply continuous_pi
  intro i
  fin_cases i <;> simp [quarticShear,binaryQuarticValue] <;> fun_prop

theorem binaryQuarticValue_ext {q p : Quartic}
    (h : ∀ x y, binaryQuarticValue q x y = binaryQuarticValue p x y) : q=p := by
  have hz (x y : ℝ) : binaryQuarticValue (q-p) x y = 0 := by
    have H := h x y
    simp only [binaryQuarticValue,Pi.sub_apply] at H ⊢
    linear_combination H
  have hn := quartic_norm_of_five_axes (q-p) (w := 0) le_rfl (fun i ↦ by simp [hz])
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hn) (norm_nonneg _)))

theorem depressedQuarticFamily_not_fourth {q : Quartic} (hq : q ∈ depressedQuarticFamily) :
    ¬IsFourthPowerQuartic q := by
  rintro ⟨a,b,c,h⟩
  let p : Quartic := ![c*a^4,4*c*a^3*b,6*c*a^2*b^2,4*c*a*b^3,c*b^4]
  have he : q=p := binaryQuarticValue_ext (fun x y ↦ by rw [h]; simp [p,binaryQuarticValue]; ring)
  obtain ⟨_,h₀,_,h₁,hbig⟩ := hq
  rw [he] at h₀ h₁ hbig
  change 1 ≤ c*a^4 at h₀
  change 4*c*a^3*b = 0 at h₁
  have hc : c ≠ 0 := fun h ↦ by norm_num [h] at h₀
  have ha : a ≠ 0 := fun h ↦ by norm_num [h] at h₀
  have hb : b=0 := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero _ ha))
  norm_num [p,hb] at hbig

theorem signedQuarticFamily_leading {q : Quartic} (hq : q ∈ signedQuarticFamily) :
    1 ≤ q 0 ∧ q 0 ≤ 2 := by
  obtain ⟨⟨d,s⟩,⟨hd,_⟩,rfl⟩ := hq
  exact ⟨hd.2.1,hd.2.2.1⟩

theorem signedQuarticFamily_not_fourth {q : Quartic} (hq : q ∈ signedQuarticFamily) :
    ¬IsFourthPowerQuartic q := by
  obtain ⟨⟨d,s⟩,⟨hd,_⟩,rfl⟩ := hq
  rintro ⟨a,b,c,H⟩
  apply depressedQuarticFamily_not_fourth hd
  refine ⟨a,b-a*s,c,fun x y ↦ ?_⟩
  have h := H (x-s*y) y
  rw [quarticShear_value,sub_add_cancel] at h
  rw [h]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
