import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DeformedQuarticSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveUnit

/-! Transporting a shifted pencil certificate through the contact unit and
the analytic coordinate change. One extra real square absorbs both the
discarded tail and the variation of the shifted constant. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem contact_tail_pullback {n k m : ℕ} {F : (Fin n → ℂ) → ℂ} {Q : (Fin k → ℂ) → ℂ}
    {r R h A M ε δ : ℝ} (hh : 0 ≤ h) (hA : 0 ≤ A) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hbudget : ε+h*M ≤ δ) (H : LocalSquareFactors Q R h A m)
    (φ : (Fin n → ℂ) → (Fin k → ℂ)) (u e : (Fin n → ℂ) → ℂ)
    (hφ : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ φ z ∧ ‖φ z‖ ≤ R)
    (hu : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ u z ∧ ‖u z‖^2 ≤ M)
    (he : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ e z ∧ ‖e z‖ ≤ ε)
    (hreal : ∀ x : Fin n → ℝ, ‖x‖ ≤ r → ∃ y : Fin k → ℝ, φ (realSlice x) = realSlice y ∧
      (u (realSlice x)).im = 0 ∧ (e (realSlice x)).im = 0 ∧
      F (realSlice x) = u (realSlice x)^2*Q (realSlice y)+e (realSlice x)) :
    LocalSquareFactors F r (2*δ) (max (3*δ) (M*A)) (m+1) := by
  let E (z : Fin n → ℂ) := e z-(h : ℂ)*u z^2
  obtain ⟨w,hw,hw₂,hwn,hwr⟩ := shifted_error_square (U := closedBall 0 r) (e := E) hδ (by
    intro z hz
    exact ((he z (mem_closedBall_zero_iff.mp hz)).1).sub (analyticAt_const.mul
      ((hu z (mem_closedBall_zero_iff.mp hz)).1.pow 2))) (by
    intro z hz
    have hr := mem_closedBall_zero_iff.mp hz
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh]
    exact (add_le_add (he z hr).2 (mul_le_mul_of_nonneg_left (hu z hr).2 hh)).trans hbudget)
  obtain ⟨v,hv,hv'⟩ := H
  let factors : Fin (m+1) → (Fin n → ℂ) → ℂ := Fin.cons w (fun i z ↦ u z*v i (φ z))
  refine ⟨factors,?_,?_⟩
  · intro j
    refine Fin.cases (fun z hz ↦ ?_) (fun i z hz ↦ ?_) j
    · exact ⟨hw _ (mem_closedBall_zero_iff.mpr hz),
        (hwn _ (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left ..)⟩
    · obtain ⟨hφa,hφn⟩ := hφ z hz
      obtain ⟨hua,hun⟩ := hu z hz
      obtain ⟨hva,hvn⟩ := hv i _ hφn
      refine ⟨hua.mul (hva.comp hφa),?_⟩
      change ‖u z*v i (φ z)‖^2 ≤ _
      rw [norm_mul,mul_pow]
      exact (mul_le_mul hun hvn (sq_nonneg _) hM).trans (le_max_right ..)
  · intro x hx
    let z := realSlice x
    have hz : ‖z‖ ≤ r := (norm_realSlice_le x).trans hx
    obtain ⟨y,hφr,hur,her,hF⟩ := hreal x hx
    have hy := (hφ z hz).2
    change φ z = realSlice y at hφr
    rw [hφr,norm_realSlice_eq] at hy
    obtain ⟨hvr,hvQ⟩ := hv' y hy
    have hwr' : (w z).im = 0 := by
      apply hwr _ (mem_closedBall_zero_iff.mpr hz)
      simpa [E,z,sub_im,mul_im,pow_two,hur,her]
    constructor
    · intro j
      refine Fin.cases hwr' ?_ j
      intro i
      change (u z*v i (φ z)).im = 0
      rw [hφr]; simp [z,mul_im,hur,hvr i]
    · have hws := hw₂ _ (mem_closedBall_zero_iff.mpr hz)
      change w z^2 = e z-(h : ℂ)*u z^2+((2*δ : ℝ) : ℂ) at hws
      change F z + _ = _
      change F z = u z^2*Q (realSlice y)+e z at hF
      rw [Fin.sum_univ_succ,hF]
      simp only [factors,Fin.cons_zero,Fin.cons_succ,mul_pow,← Finset.mul_sum,hφr]
      change _ = w z^2 + u z^2 * ∑ i, v i (φ z)^2
      rw [hφr,← hvQ,hws]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
