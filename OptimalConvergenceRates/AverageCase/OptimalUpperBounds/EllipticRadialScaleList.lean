import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialBinVolume
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticShellIndexCount

/-! A logarithmic list of radial bins fixed before sampling. The smallest bin
has radius `√τ`. Positive radii are rounded up to the nearest power of two. -/

noncomputable section

open Finset Set
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_radial_scale_list {B K τ : ℝ} (hB : 1 ≤ B) (hK : 1 ≤ K) (hτ : 0 < τ)
    (hKτ : K*τ ≤ 1) :
    ∃ (n : ℕ) (radius : Fin n → ℝ) (kind : Fin n → EllipticRadialBin),
      (n:ℝ) ≤ 2+2*((|Real.log τ|+Real.log B)/Real.log 2) ∧
      (∀ i, 0 < radius i ∧ radius i ≤ 1 ∧ K*τ*(radius i)^3 ≤ 1 ∧ (kind i).admissible K τ (radius i)) ∧
      ∀ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ → ρ ≤ 1/2 → τ ≤ B*ρ^2 →
        (bin = .small → ρ = Real.sqrt τ) → ∃ i, kind i = bin ∧ ρ ≤ radius i ∧ radius i ≤ 2*ρ := by
  classical
  let I := (quarticScaleIndices B τ).filter (fun k : ℤ ↦ (2:ℝ)^k ≤ 1)
  let e := Fintype.equivFin (Option ↥I)
  let R : Option ↥I → ℝ
    | none => Real.sqrt τ
    | some k => (2:ℝ)^(k.val)
  let bin : Option ↥I → EllipticRadialBin
    | none => .small
    | some _ => .positive
  have hτ₁ := (le_mul_of_one_le_left hτ.le hK).trans hKτ
  have hK₀ := zero_lt_one.trans_le hK
  have hB₀ := zero_lt_one.trans_le hB
  have h₀ : Real.sqrt τ ≤ 1 := (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    (by nlinarith only [Real.sq_sqrt hτ.le,hτ₁])
  have hr (k : Option ↥I) : 0 < R k ∧ R k ≤ 1 ∧ (bin k).admissible K τ (R k) := by
    cases k with
    | none => exact ⟨Real.sqrt_pos.mpr hτ,h₀,h₀,(Real.sq_sqrt hτ.le).le.trans (le_mul_of_one_le_left hτ.le hK)⟩
    | some k => exact ⟨zpow_pos (by norm_num) _,(mem_filter.mp k.property).2,trivial⟩
  refine ⟨Fintype.card (Option ↥I),fun i ↦ R (e.symm i),fun i ↦ bin (e.symm i),?_,?_,?_⟩
  · have hc : (I.card:ℝ) ≤ (quarticScaleIndices B τ).card := Nat.cast_le.mpr (card_filter_le ..)
    simp only [Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
    linarith only [hc,quarticScaleIndices_card (η:=τ) hB]
  · intro i
    obtain ⟨hp,hq,hw⟩ := hr (e.symm i)
    exact ⟨hp,hq,(mul_le_of_le_one_right (mul_nonneg hK₀.le hτ.le) (pow_le_one₀ hp.le hq)).trans hKτ,hw⟩
  · intro kind ρ hρ hρ₂ hscale hsmall
    cases kind with
    | small =>
      refine ⟨e none,by simp [bin],?_,?_⟩
      · simpa only [e.symm_apply_apply,R] using (hsmall rfl).le
      · simpa only [e.symm_apply_apply,R,← hsmall rfl] using (show ρ ≤ 2*ρ by linarith only [hρ])
    | positive =>
      obtain ⟨m,hm,hm'⟩ := exists_mem_Ioc_zpow hρ (by norm_num : (1:ℝ)<2)
      have hr' : (2:ℝ)^(m+1) ≤ 2*ρ := by rw [zpow_add_one₀ (by norm_num)]; linarith only [hm]
      have hhi : (2:ℝ)^(m+1) ≤ 1 := hr'.trans (by linarith only [hρ₂])
      have hρ₁ : ρ ≤ 1 := by linarith
      have hρsq : ρ^2 ≤ ρ := by nlinarith only [mul_le_of_le_one_right hρ.le hρ₁]
      have hlow : τ/B ≤ (2:ℝ)^(m+1) :=
        (((div_le_iff₀ hB₀).mpr (by linarith only [hscale]) : τ/B ≤ ρ^2).trans hρsq).trans hm'
      have hi : m+1 ∈ I := mem_filter.mpr ⟨mem_quarticScaleIndices hB hτ hlow (hhi.trans hB),hhi⟩
      refine ⟨e (some ⟨m+1,hi⟩),by simp [bin],?_,?_⟩
      · simpa only [e.symm_apply_apply,R] using hm'
      · simpa only [e.symm_apply_apply,R] using hr'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
