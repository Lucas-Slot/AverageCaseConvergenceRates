import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedSampledQuarticBin
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AboveFloorQuarticBins

/-! Classification of the signed quartic on the five rotated sampled flags.
The coefficient neighborhoods are shared across rotations, forms and integer bins. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem rotated_sampled_above_floor_charts (h : ℕ) {c δ R t M Q G Z : ℝ} (hδ : 0 < δ)
    (hR : 0 < R) (ht : 0 < t) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z)
    (Zframe : ℝ) (U₀ : (Fin 5 → ℝ) → Set (Fin 5 → ℝ))
    (hU₀ : ∀ q ∈ quarticNonfloorSet, (∀ x y, 0 ≤ binaryQuarticValue q x y) →
      ¬IsFourthPowerQuartic q → SignedQuarticModel q → ∃ Rq > 0, ball q Rq ⊆ U₀ q) :
    ∃ (I : Finset quarticNonfloorSet) (R' B₀ C ε : ℝ), 0 < R' ∧ 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧
    ∀ {d : ℕ}, 2 ≤ d → ∀ {a B H J V : ℝ} {ha : 0 < a} {x : Fin (3+h) → ℝ}
      {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V), a ≤ 1 →
      ‖frameParameters x U‖ ≤ Zframe → 0 ≤ J → ∀ i : Fin 5,
      let T := quarticTestRotation i
      ∃ S' : SampledPlanarResidual F x ((softFlagRotation h T).trans U) P a (δ / 2)
          ha (half_pos hδ) c B R' t (2*H) (2*J) (4*M) (4*Q) (4*V),
        ∀ {r j : ℝ} (hr : 0 < r) (hj : 0 < j) (m : ℤ) (e : ℝ),
        let A := (2 : ℝ)^m
        let q := shearBinQuartic
          (realQuarticAxisRow (movingRealRows (realChartValue S.b) 0).2.2 (quarticTestAxis i)) A j e
        (movingRealRows (realChartValue (S'.signedProfile hr hj ((2 : ℝ)^(m-2)) e)) 0).2.2 = q ∧
        (P.r = r → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z → C*(r/a)/(Real.sqrt A*j^3) ≤ ε →
          q ∈ quarticNonfloorSet →
          (∃ p ∈ I, (∀ x y, 0 ≤ binaryQuarticValue p.val x y) ∧ SignedQuarticModel p.val ∧
            ¬IsFourthPowerQuartic p.val ∧ q ∈ U₀ p.val) ∨
          ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
            (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2))) := by
  obtain ⟨R', hR', hrot⟩ := rotated_sampled_signed_bin h (c := c) hδ hR Zframe
  obtain ⟨I, B₀, C, ε, hB₀, hC, hε, hcover⟩ :=
    sampled_above_floor_charts (show 0 ≤ 4*M by positivity) ht
      (show 0 ≤ 4*Q by positivity) hG hZ U₀ hU₀
  refine ⟨I, R', B₀, 2*C, ε, hR', hB₀, by positivity, hε, ?_⟩
  intro d hd a B H J V ha x U F P S ha₁ hframe hJ i T
  obtain ⟨S', _, hrow⟩ := hrot hd S ha₁ hframe ht hJ hM i
  refine ⟨S', ?_⟩
  intro r j hr hj m e A q
  have heq := hrow hr hj m e
  refine ⟨heq, ?_⟩
  intro hPr hwidth hscale hratio hnonfloor
  have hA : 0 < A := by dsimp [A]; positivity
  have hA' : 0 < (2 : ℝ)^(m-2) := by positivity
  have hpow : (2 : ℝ)^(m-2) = A/4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [A]
  have hsqrt : Real.sqrt ((2 : ℝ)^(m-2)) = Real.sqrt A/2 := by
    rw [hpow, Real.sqrt_div hA.le]
    norm_num
  have hscale' : Real.sqrt ((2 : ℝ)^(m-2))*j^2 ≤ Z := by
    rw [hsqrt]
    exact (mul_le_mul_of_nonneg_right (by linarith only [Real.sqrt_nonneg A]) (sq_nonneg j)).trans hscale
  have hratio' : C*(r/a)/(Real.sqrt ((2 : ℝ)^(m-2))*j^3) ≤ ε := by
    rw [hsqrt]
    convert hratio using 1 <;> ring
  have hc := hcover S' hr hj hA' e hPr hwidth hscale' hratio' (heq.symm ▸ hnonfloor)
  rw [heq] at hc
  rcases hc with hw | ⟨k, hk, hcert⟩
  · exact Or.inl hw
  · right
    refine ⟨k, hk, ?_⟩
    have hm : max (4*M*B₀) (2*(2*H)^2) = 4*max (M*B₀) (2*H^2) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1 <;> ring
    rw [hm] at hcert
    convert hcert using 2 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
