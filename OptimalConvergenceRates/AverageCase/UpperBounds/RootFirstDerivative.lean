import OptimalConvergenceRates.AverageCase.UpperBounds.CenteredRadialBounds
import OptimalConvergenceRates.AverageCase.UpperBounds.SharpRootBudget
import OptimalConvergenceRates.QuarticConvergence.Sphere.Analysis.JetBounds

/-! The Glaeser first-derivative input for the sharp square-root recurrence. -/

open Finset Set Filter MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

/-- A positive square root of a nonnegative function with normalized derivatives through order
six has a uniform first derivative.  The deliberately coarse constant `2 * M` is sufficient for
the higher-order recurrence and avoids any square-root scaling bookkeeping. -/
theorem root_firstDerivative_le_of_normalized_bound
    {n : ℕ} {F w : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {M C : ℝ}
    (hM : 1 ≤ M)
    (hC : 0 < C)
    (hGlaeser : ∀ u : (Fin n → ℝ) → ℝ, NormalizedNonnegativeC6 u → ∀ x,
      ‖iteratedFDeriv ℝ 1 u x‖ ≤
        C * nonnegativeJetScale u x * Real.sqrt (u x))
    (hF : ContDiff ℝ 6 F)
    (hnorm : NormalizedNonnegativeC6 (fun y ↦ M⁻¹ * F y))
    (hw : ContDiff ℝ 1 w)
    (hsq : (fun y ↦ w y * w y) =ᶠ[𝓝 x] F)
    (hwx : 0 < w x) :
    ‖iteratedFDeriv ℝ 1 w x‖ ≤ C * M := by
  let u : (Fin n → ℝ) → ℝ := fun y ↦ M⁻¹ * F y
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hMinv0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
  have hMinv1 : M⁻¹ ≤ 1 := (inv_le_one₀ hMpos).2 hM
  have huD0 := hGlaeser u hnorm x
  have huD : ‖iteratedFDeriv ℝ 1 u x‖ ≤ C * Real.sqrt (u x) := by
    calc
      ‖iteratedFDeriv ℝ 1 u x‖ ≤
           C * nonnegativeJetScale u x * Real.sqrt (u x) := huD0
      _ ≤ C * 1 * Real.sqrt (u x) := by
        gcongr
        exact nonnegativeJetScale_le_one hnorm x
      _ = C * Real.sqrt (u x) := by ring
  have hsqx : w x * w x = F x := hsq.self_of_nhds
  have huNonneg : 0 ≤ u x := hnorm.nonnegative x
  have huUpper : u x ≤ w x ^ 2 := by
    dsimp [u]
    rw [← hsqx]
    nlinarith [mul_nonneg hMinv0 (sq_nonneg (w x)),
      mul_le_mul_of_nonneg_right hMinv1 (sq_nonneg (w x))]
  have hsqrtu : Real.sqrt (u x) ≤ w x := by
    have hsqrtSq : Real.sqrt (w x ^ 2) = w x := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hwx]
    rw [← hsqrtSq]
    exact Real.sqrt_le_sqrt huUpper
  have huScaled : M⁻¹ * ‖iteratedFDeriv ℝ 1 F x‖ =
      ‖iteratedFDeriv ℝ 1 u x‖ := by
    have hFat : ContDiffAt ℝ 1 F x := (hF.of_le (by norm_num)).contDiffAt
    dsimp [u]
    rw [show (fun y ↦ M⁻¹ * F y) = M⁻¹ • F by rfl,
      iteratedFDeriv_const_smul_apply hFat, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hMinv0]
  have hscaled : M⁻¹ * ‖iteratedFDeriv ℝ 1 F x‖ ≤ C * w x := by
    rw [huScaled]
    exact huD.trans (mul_le_mul_of_nonneg_left hsqrtu hC.le)
  have hDF : ‖iteratedFDeriv ℝ 1 F x‖ ≤ M * (C * w x) := by
    exact (inv_mul_le_iff₀ hMpos).mp hscaled
  have hderivEq : fderiv ℝ (fun y ↦ w y * w y) x = fderiv ℝ F x := hsq.fderiv_eq
  have hwDiff : DifferentiableAt ℝ w x :=
    (hw.differentiable (by norm_num)).differentiableAt
  have hCLM : (2 * w x) • fderiv ℝ w x = fderiv ℝ F x := by
    rw [← hderivEq]
    change (2 * w x) • fderiv ℝ w x = fderiv ℝ (w * w) x
    rw [fderiv_mul hwDiff hwDiff]
    module
  have hnormEq : (2 * w x) * ‖iteratedFDeriv ℝ 1 w x‖ =
      ‖iteratedFDeriv ℝ 1 F x‖ := by
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, ← hCLM,
      norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hwx)]
  rw [← hnormEq] at hDF
  have hnorm0 : 0 ≤ ‖iteratedFDeriv ℝ 1 w x‖ := norm_nonneg _
  nlinarith [mul_pos hC hMpos]

/-- Uniform first-derivative control for any local positive square root of the centered compact
radial extension of a BW-unit form. -/
theorem exists_centeredCompactRadialRoot_firstDerivative_bound {n D : ℕ}
    (hn : 3 ≤ n) :
    ∃ U : ℝ, 0 < U ∧ ∀ (G : Form n D), G.bwNorm = 1 →
      ∀ (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
        ContDiff ℝ 1 w →
        (fun y ↦ w y * w y) =ᶠ[𝓝 x]
          compactRadialExtension
            (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)) →
        0 < w x → ‖iteratedFDeriv ℝ 1 w x‖ ≤ U := by
  have hnpos : 0 < n := by omega
  obtain ⟨K, hK, hradial⟩ := compactRadialExtension_deriv_le_sphereC6Norm hn
  let R := Form.coefficientRadiusBound n D
  let B := formSphereRotBudget n D 6 + 1
  let S := R * B
  let M := max 1 (max S (K * S))
  have hR : 0 < R := Form.coefficientRadiusBound_pos n D
  have hB : 0 < B := by
    dsimp [B]
    linarith [formSphereRotBudget_nonneg (D := D) (q := 6) hnpos]
  have hS : 0 < S := mul_pos hR hB
  have hM : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨Cg, hCg, hGlaeser⟩ := nonnegative_first_derivative_bound (n := n)
  refine ⟨Cg * M, mul_pos hCg hMpos, ?_⟩
  intro G hunit w x hw hsq hwx
  let P : MvPolynomial (Fin n) ℝ :=
    G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial)
  let F : (Fin n → ℝ) → ℝ := compactRadialExtension P
  have hcoeff : G.coeffL1 ≤ R := by
    calc
      G.coeffL1 ≤ G.bwNorm * R := G.coeffL1_le_bwNorm_mul_coefficientRadiusBound
      _ = R := by rw [hunit, one_mul]
  have hrot : sphereC6Norm P ≤ S := by
    change sphereRotNorm 6 P ≤ S
    calc
      sphereRotNorm 6 P ≤ G.coeffL1 * B := sphereRotNorm_centeredForm_le hnpos 6 G
      _ ≤ R * B := mul_le_mul_of_nonneg_right hcoeff hB.le
      _ = S := rfl
  have hPnonneg : SphereNonnegative P := by
    intro y hy
    dsimp [P]
    exact centerAtSphereMin_nonnegative G.toMvPolynomial y hy
  have hFnonneg : ∀ y, 0 ≤ F y := by
    intro y
    exact compactRadialExtension_nonnegative hPnonneg y
  have hFsmooth : ContDiff ℝ 6 F := by
    dsimp [F]
    exact compactRadialExtension_contDiff P
  have hFcompact : HasCompactSupport F := by
    dsimp [F]
    exact compactRadialExtension_hasCompactSupport P
  have hFderiv : ∀ j, j ≤ 6 → ∀ y,
      ‖iteratedFDeriv ℝ j F y‖ ≤ M := by
    intro j hj y
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact (norm_compactRadialExtension_le_sphereC6Norm hnpos P y).trans
        (hrot.trans (le_max_left S (K * S) |>.trans (le_max_right 1 _)))
    · have hjpos : 1 ≤ j + 1 := by omega
      have hj6 : j + 1 ≤ 6 := hj
      exact (hradial P (j + 1) hjpos hj6 y).trans <|
        (mul_le_mul_of_nonneg_left hrot (zero_le_one.trans hK)).trans <| by
          exact (le_max_right S (K * S)).trans (le_max_right 1 _)
  have hnormalized : NormalizedNonnegativeC6 (fun y ↦ M⁻¹ * F y) :=
    normalizedNonnegativeC6_of_bound hFnonneg hFsmooth hFcompact M hMpos hFderiv
  exact root_firstDerivative_le_of_normalized_bound hM hCg hGlaeser hFsmooth hnormalized hw
    (by simpa [F, P] using hsq) hwx

end OptimalConvergenceRates.AverageCase.UpperBounds
