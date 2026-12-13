import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTrueQuarticLower
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticFiveBins
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticWidthFloor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticBinSeparation

/-! The true quartic on a stopped form belongs to the small-amplitude shell
or to the countable family of five-rotation dyadic charts. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_true_quartic_bins {t M V : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (hV : 0 ≤ V) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {h d : ℕ} {a δ c B R H J Q : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V),
    P.r/a ≤ t/8 → ∀ {l L : ℝ}, 0 < l → l ≤ a → a ≤ 2*l → 0 < L →
    let q := (movingRealRows (realChartValue S.b) 0).2.2
    ‖q‖ ≤ C₀*(P.r/a) ∨ ∃ (i : Fin 5) (m n z : ℤ),
      let c := realQuarticAxisRow q (quarticTestAxis i)
      let A := (2 : ℝ)^m
      let j := (2 : ℝ)^n
      let b := j*z
      ‖q‖/200 ≤ c 0 ∧ c 0 ≤ C₁*‖q‖ ∧ |depressionShear c| ≤ C₁ ∧
      SignedQuarticBin c (signedWidthFloor L (P.r/l)) m n z ∧ |(z : ℝ)| ≤ C₁/j + 1 ∧
      P.r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L ∧
      (1/(16*L) < P.r/(a*j)/(Real.sqrt A*j^2) ∨ shearBinQuartic c A j b ∈ quarticNonfloorSet) := by
  obtain ⟨C, hC, hh⟩ := sampled_true_quartic_lower ht hM hV
  obtain ⟨C₁, hC₁, hb⟩ := signed_quartic_five_bins
  refine ⟨200*C, C₁, by positivity, hC₁, ?_⟩
  intro h d a δ c B R H J Q ha hδ p U F P S hratio l L hl hla hal hL q
  let ε := C * (P.r/a)
  have hε : 0 < ε := mul_pos hC (div_pos P.threshold_pos ha)
  by_cases hsmall : ‖q‖ ≤ 200 * ε
  · exact Or.inl (by simpa only [ε, mul_assoc] using hsmall)
  have hnon (x y : ℝ) (hu : x^2+y^2=1) : -ε ≤ binaryQuarticValue q x y := by
    have H (z w : ℝ) (hw : z^2+w^2=1) : |z| ≤ 1 := by
      exact abs_le.mpr ⟨by nlinarith only [hw, sq_nonneg w, sq_nonneg (z+1)],
        by nlinarith only [hw, sq_nonneg w, sq_nonneg (z-1)]⟩
    have hnorm : ‖(![x,y] : Fin 2 → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · exact H x y hu
      · exact H y x (by linarith only [hu])
    exact hh S hratio ![x,y] hnorm
  obtain ⟨i,m,n,z,hcmp,hsize,hshear,hbin,hz⟩ := hb q hε.le (lt_of_not_ge hsmall) hnon
    (signedWidthFloor L (P.r/l)) (fun A hA ↦ signedWidthFloor_pos hL (div_pos P.threshold_pos hl) hA)
  let c' := realQuarticAxisRow q (quarticTestAxis i)
  let A := (2 : ℝ)^m
  let j := (2 : ℝ)^n
  have hA : 0 < A := by dsimp [A]; positivity
  have hj : 0 < j := by dsimp [j]; positivity
  have hbin' := hbin
  obtain ⟨h₀,h₀',hf,he,_,h₁,h₂,h₃,h₄,halt,hlo,hhi,hn⟩ := hbin'
  obtain ⟨hupper,hlower⟩ := signedWidthFloor_shell hL P.threshold_pos hl hla hal hA hj hf
  refine Or.inr ⟨i, m, n, z, hcmp, hsize, hshear, hbin, hz, hupper, ?_⟩
  rcases halt with hfloor | hlarge
  · exact Or.inl (hlower hfloor)
  · exact Or.inr (signed_quartic_above_floor hA hj (hA.trans_le h₀).ne' hn hlo hhi hlarge)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
