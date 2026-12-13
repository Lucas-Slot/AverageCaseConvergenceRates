import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticModels
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedAlmostNonnegative
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedQuarticBinSeparation
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FiniteQuarticNeighborhoods

/-! Finite choice of neighborhoods for actual above-floor bins. Each limit center
is nonnegative, has a positive leading coefficient and is outside the fourth powers. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem finite_above_floor_charts (U : (Fin 5 → ℝ) → Set (Fin 5 → ℝ))
    (hU : ∀ q ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue q x y) →
      ¬IsFourthPowerQuartic q → SignedQuarticModel q → ∃ R > 0, ball q R ⊆ U q) :
    ∃ (F : Finset quarticNonfloorSet) (ε : ℝ), 0 < ε ∧
      ∀ p ∈ quarticNonfloorSet,
      (∀ x y : ℝ, -ε*max 1 ((|x|+|y|)^4) ≤ binaryQuarticValue p x y) →
      ∃ q ∈ F, (∀ x y, 0 ≤ binaryQuarticValue q.val x y) ∧
        SignedQuarticModel q.val ∧ ¬IsFourthPowerQuartic q.val ∧ p ∈ U q.val := by
  classical
  have localChart (q : quarticNonfloorSet) : ∃ R > (0:ℝ),
      (∀ x y, 0 ≤ binaryQuarticValue q.val x y) → ball q.val R ⊆ U q.val := by
    by_cases hn : ∀ x y, 0 ≤ binaryQuarticValue q.val x y
    · obtain ⟨R,hR,hsub⟩ := hU _ q.property hn (quarticNonfloorSet_not_fourthPower q.property)
        (signed_quartic_model (zero_lt_one.trans_le q.property.1) hn)
      exact ⟨R,hR,fun _ ↦ hsub⟩
    · exact ⟨1,zero_lt_one,fun h ↦ False.elim (hn h)⟩
  choose R hR hsub using localChart
  obtain ⟨F,ε,hε,H⟩ := finite_quartic_neighborhoods quarticNonfloorSet_compact R (fun q _ ↦ hR q)
  refine ⟨F,ε,hε,?_⟩
  intro p hp htest
  obtain ⟨q,hq,hn,hnear⟩ := H p hp htest
  exact ⟨q,hq,hn,signed_quartic_model (zero_lt_one.trans_le q.property.1) hn,
    quarticNonfloorSet_not_fourthPower q.property,
    hsub q hn (by simpa only [mem_ball,dist_eq_norm] using hnear)⟩

/-- A sufficiently separated, sampled signed chart above the width floor has a zero-height
certificate or belongs to one of finitely many model neighborhoods. -/
theorem sampled_above_floor_charts {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (U₀ : (Fin 5 → ℝ) → Set (Fin 5 → ℝ))
    (hU : ∀ q ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue q x y) →
      ¬IsFourthPowerQuartic q → SignedQuarticModel q → ∃ R > 0, ball q R ⊆ U₀ q) :
    ∃ (I : Finset quarticNonfloorSet) (B₀ C ε : ℝ), 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      let q := (movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2
      τ ≤ ε → q ∈ quarticNonfloorSet →
      (∃ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧
        SignedQuarticModel p.val ∧ ¬IsFourthPowerQuartic p.val ∧ q ∈ U₀ p.val) ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨I, η, hη, Hcover⟩ := finite_above_floor_charts U₀ hU
  obtain ⟨B₀, C, ε, K, hB₀, hC, hε, hK, Hneg⟩ :=
    signed_quartic_negative_part hM ht hQ hG hZ (W := 24) (by norm_num)
  refine ⟨I, B₀, C, min ε (η / K), hB₀, hC, lt_min hε (div_pos hη hK), ?_⟩
  intro h d a δ c B R H J V ha hδ x U F P S r j A hr hj hA e hPr he hZ' τ q hτ hq
  have hKτ : K * τ ≤ η := by
    simpa only [mul_comm K] using (le_div_iff₀ hK).mp (hτ.trans (min_le_right ..))
  rcases Hneg S hr hj hA e hPr he hZ' (hτ.trans (min_le_left ..))
      (ne_of_gt (zero_lt_one.trans_le hq.1)) hq.2.2.1 with hneg | hcert
  · left
    apply Hcover q hq
    intro x y
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hKτ) (zero_le_one.trans (le_max_left ..))).trans
      (hneg x y)
  · exact Or.inr hcert

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
