import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticDyadicBins

/-! Initial leading-axis selection together with dyadic amplitude, width, and shear
representatives. The shear bound is uniform over all five initial rotations. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private abbrev Quartic := Fin 5 → ℝ

def SignedQuarticBin (q : Quartic) (floorWidth : ℝ → ℝ) (m n z : ℤ) : Prop :=
  let A := (2 : ℝ)^m
  let J := (2 : ℝ)^n
  let x := depressionShear q
  let b := J * z
  let c := quarticShear q x
  A ≤ q 0 ∧ q 0 < 2*A ∧ floorWidth A ≤ J ∧ |b-x| ≤ J ∧
        |(z : ℝ)| ≤ |x|/J + 1 ∧ c 1 = 0 ∧
        |c 2| ≤ A*J^2 ∧ |c 3| ≤ A*J^3 ∧ |c 4| ≤ A*J^4 ∧
        (J/2 < floorWidth A ∨ A*(J/2)^2 < |c 2| ∨ A*(J/2)^3 < |c 3| ∨ A*(J/2)^4 < |c 4|) ∧
        1 ≤ shearBinQuartic q A J b 0 ∧ shearBinQuartic q A J b 0 ≤ 2 ∧
        ‖shearBinQuartic q A J b‖ ≤ 24

theorem realQuarticAxisRow_leading (q : Quartic) (e : Fin 2 → ℝ) :
    realQuarticAxisRow q e 0 = binaryQuarticValue q (e 0) (e 1) := by
  simpa [binaryQuarticValue] using realQuarticAxisRow_value q e 1 0

theorem realQuarticAxisRow_norm (e : Fin 2 → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : Quartic, ‖realQuarticAxisRow q e‖ ≤ K*‖q‖ := by
  let B := binaryFormChange 4 (vertexNormal e 0) (e 0) (vertexNormal e 1) (e 1)
  let K := ∑ i, ∑ j, |B i j|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun q ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg q))).mpr ?_⟩
  intro i
  change |∑ j, B i.rev j * q j| ≤ K * ‖q‖
  calc _ ≤ ∑ j, |B i.rev j * q j| := abs_sum_le_sum_abs ..
       _ ≤ ∑ j, |B i.rev j| * ‖q‖ := by
          apply sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm q j) (abs_nonneg _)
       _ = (∑ j, |B i.rev j|) * ‖q‖ := (sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right
         (single_le_sum (f := fun i ↦ ∑ j, |B i j|) (fun _ _ ↦ by positivity) (mem_univ i.rev)) (norm_nonneg _)

/-- Beyond the small-amplitude cutoff, a fixed list of five unit axes suffices.
The upper norm bound and the bound on the integer shear parameter are uniform. -/
theorem signed_quartic_five_bins :
    ∃ C > 0, ∀ (q : Quartic) {ε : ℝ}, 0 ≤ ε → 200*ε < ‖q‖ →
      (∀ x y : ℝ, x^2+y^2=1 → -ε ≤ binaryQuarticValue q x y) →
      ∀ floorWidth : ℝ → ℝ, (∀ A > 0, 0 < floorWidth A) →
      ∃ (i : Fin 5) (m n z : ℤ), let c := realQuarticAxisRow q (quarticTestAxis i)
        ‖q‖/200 ≤ c 0 ∧ c 0 ≤ C*‖q‖ ∧ |depressionShear c| ≤ C ∧
        SignedQuarticBin c floorWidth m n z ∧ |(z : ℝ)| ≤ C/(2:ℝ)^n + 1 := by
  choose K hK hbound using fun i : Fin 5 ↦ realQuarticAxisRow_norm (quarticTestAxis i)
  let B := 1 + ∑ i, K i
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ hK i)
  have hKB (i : Fin 5) : K i ≤ B := by
    have H := single_le_sum (f := K) (fun j _ ↦ hK j) (mem_univ i)
    dsimp [B]
    linarith
  refine ⟨50*B, by positivity, ?_⟩
  intro q ε hε hlarge hn floorWidth hf
  obtain ⟨i, hi⟩ := signed_quartic_leading_axis q hε hlarge hn
  let c := realQuarticAxisRow q (quarticTestAxis i)
  have hc : ‖q‖/200 ≤ c 0 := by rw [show c 0 = _ from realQuarticAxisRow_leading q _]; exact hi
  have hq : 0 < ‖q‖ := (by positivity : 0 ≤ 200*ε).trans_lt hlarge
  have h₀ : 0 < c 0 := (by positivity : 0 < ‖q‖/200).trans_le hc
  have hcN : ‖c‖ ≤ B*‖q‖ := (hbound i q).trans (mul_le_mul_of_nonneg_right (hKB i) (norm_nonneg _))
  have hs : |depressionShear c| ≤ 50*B := (quartic_depression c h₀).2.trans
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [hcN, mul_le_mul_of_nonneg_left hc hB.le]))
  obtain ⟨m, n, z, hbin⟩ := signed_quartic_dyadic_bins c h₀ floorWidth hf
  refine ⟨i, m, n, z, hc, ?_, hs, hbin, ?_⟩
  · have H : c 0 ≤ ‖c‖ := (le_abs_self _).trans (norm_le_pi_norm c 0)
    nlinarith only [H, hcN, mul_nonneg hB.le (norm_nonneg q)]
  · exact hbin.2.2.2.2.1.trans (by gcongr)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
