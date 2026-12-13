import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryUnitEstimate

/-! Cauchy bounds for the true pure-slot response in the outer binary chart.
The amplitude and the linear change of soft variables may be anisotropic.
Only the normalized binary test polynomial enters the derivative bound. -/

noncomputable section
open Set Metric Complex MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_jet_response (h d j : ℕ) (hd : 1 ≤ d) (hj : j ≤ 2*d)
    {c δ R t J L Z : ℝ} (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hZ : 0 ≤ Z) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)},
      ‖frameParameters p U‖ ≤ L → ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {B H M Q V : ℝ}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (A : MvPolynomial (Fin 2) ℝ) (hA : A.IsHomogeneous j),
        ∀ {s : ℝ}, 0 < s → P.r/a ≤ s → s ≤ τ →
        ∀ (T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (m : ℂ) (q : (Fin 2 → ℂ) → ℂ) (r W : ℝ),
        AnalyticOnNhd ℂ q (ball 0 r) →
        (∀ z ∈ ball 0 r, ‖T z‖ ≤ Z*s ∧ q z = m*((δ*a : ℝ) : ℂ)^j*evalComplex (T z) A ∧ ‖q z‖ ≤ W) →
        let G := (fullProjectiveJet p U).symm (pureSoftJet hj A hA)
        let e (z : Fin 2 → ℂ) := m*S.stationaryImpulse G (T z)-q z
        ∀ (k : ℕ) {η : ℝ}, 0 < η → ∀ x : Fin 2 → ℝ, ‖x‖ < r-(k : ℝ)*η →
        ∀ v : Fin k → Fin 2 → ℝ, (∀ i, ‖v i‖ ≤ 1) →
          |iteratedFDeriv ℝ k (fun y ↦ (e (realSlice y)).re) x v| ≤ (2/η)^k*(W*C*s) := by
  obtain ⟨τ,C,hτ,hC,hh⟩ := stationary_unit_estimate (c := c) (L := L) h d j hd hj hδ hR ht hJ hZ
  refine ⟨τ,C,hτ,hC,?_⟩
  intro p U hp a ha ha₁ F P B H M Q V S A hA s hs hσ hsτ T m q r W hq hT G e k η hη x hx v hv
  have H (z) (hz : z ∈ ball 0 r) := hh hp ha ha₁ S A hA hs hσ hsτ (T z) (hT z hz).1
  apply realSlice_tensor_bound hη (f := e) (R := r) _ _ hx v hv
  · intro z hz
    exact (analyticAt_const.mul ((H z hz).1.comp (T.analyticAt z))).sub (hq z hz)
  · intro z hz
    let u := ((δ*a : ℝ) : ℂ)^j*evalComplex (T z) A
    have hqu : q z = m*u := (hT z hz).2.1.trans (mul_assoc ..)
    have hdiff : e z = m*(S.stationaryImpulse G (T z)-u) := by
      dsimp only [e]
      rw [hqu,mul_sub]
    rw [hdiff,norm_mul]
    have hnorm := mul_le_mul_of_nonneg_left (H z hz).2 (norm_nonneg m)
    change ‖m‖ * ‖S.stationaryImpulse G (T z)-u‖ ≤ ‖m‖*(‖u‖*(C*s)) at hnorm
    rw [←mul_assoc,←norm_mul m u,←hqu] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_right (hT z hz).2.2 (by positivity)).trans_eq (mul_assoc ..).symm)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
