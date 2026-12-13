import OptimalConvergenceRates.AverageCase.Kostlan.OrthogonalInvariance
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCritical
import OptimalConvergenceRates.AverageCase.UpperBounds.KostlanPoleChart

/-!
# An orthogonal frame adapted to a stereographic chart

The normalized chart differential, together with the chart point itself, forms an
orthonormal basis of ambient space.  The resulting ambient rotation lets us transport
the explicit Kostlan jet law at a pole to every chart point.
-/

open Finset
open scoped BigOperators InnerProductSpace

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan


/-- The ambient frame associated to a stereographic chart point. Its first `d` vectors are the normalized chart-coordinate tangent vectors; its last vector is `sign` times the chart point. -/
def stereographicFrame {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) (j : Fin (d + 1)) :
    Fin (d + 1) → ℝ :=
  Fin.lastCases
    (sign • stereographic sign u)
    (fun i ↦ (chartScale u)⁻¹ • stereographicDifferential sign u (Pi.single i 1)) j

@[simp]
theorem stereographicFrame_last {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) :
    stereographicFrame sign u (Fin.last d) = sign • stereographic sign u := by
  simp [stereographicFrame]

@[simp]
theorem stereographicFrame_castSucc {d : ℕ} (sign : ℝ) (u : Fin d → ℝ) (i : Fin d) :
    stereographicFrame sign u i.castSucc =
      (chartScale u)⁻¹ • stereographicDifferential sign u (Pi.single i 1) := by
  simp [stereographicFrame]


theorem dot_stereographicFrame {d : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) (i j : Fin (d + 1)) :
    dot (stereographicFrame sign u i) (stereographicFrame sign u j) =
      if i = j then 1 else 0 := by
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp only [stereographicFrame_last, dot, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ x, sign * stereographic sign u x * (sign * stereographic sign u x) =
            sign ^ 2 * ∑ x, stereographic sign u x ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = 1 := by rw [hsign, sum_sq_stereographic hsign]; ring
    · simp only [stereographicFrame_last, stereographicFrame_castSucc]
      rw [if_neg ((Fin.castSucc_ne_last b).symm)]
      simp only [dot, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, sign * stereographic sign u x *
          ((chartScale u)⁻¹ * stereographicDifferential sign u (Pi.single b 1) x)) =
          (sign * (chartScale u)⁻¹) * dot (stereographic sign u)
            (stereographicDifferential sign u (Pi.single b 1)) by
        change (∑ x, sign * stereographic sign u x *
          ((chartScale u)⁻¹ * stereographicDifferential sign u (Pi.single b 1) x)) =
          (sign * (chartScale u)⁻¹) * ∑ x, stereographic sign u x *
            stereographicDifferential sign u (Pi.single b 1) x
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      rw [dot_stereographic_stereographicDifferential_eq_zero hsign]
      ring
  · refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · rw [if_neg (Fin.castSucc_ne_last a)]
      simp only [stereographicFrame_castSucc, stereographicFrame_last, dot,
        Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, ((chartScale u)⁻¹ *
          stereographicDifferential sign u (Pi.single a 1) x) *
          (sign * stereographic sign u x)) =
          (chartScale u)⁻¹ * sign * dot (stereographic sign u)
            (stereographicDifferential sign u (Pi.single a 1)) by
        change (∑ x, (chartScale u)⁻¹ * stereographicDifferential sign u
          (Pi.single a 1) x * (sign * stereographic sign u x)) =
          ((chartScale u)⁻¹ * sign) * ∑ x, stereographic sign u x *
            stereographicDifferential sign u (Pi.single a 1) x
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      rw [dot_stereographic_stereographicDifferential_eq_zero hsign]
      ring
    · simp only [stereographicFrame_castSucc, dot, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, ((chartScale u)⁻¹ *
          stereographicDifferential sign u (Pi.single a 1) x) *
          ((chartScale u)⁻¹ * stereographicDifferential sign u (Pi.single b 1) x)) =
          (chartScale u)⁻¹ ^ 2 *
            dot (stereographicDifferential sign u (Pi.single a 1))
              (stereographicDifferential sign u (Pi.single b 1)) by
        change (∑ x, (chartScale u)⁻¹ * stereographicDifferential sign u
          (Pi.single a 1) x * ((chartScale u)⁻¹ *
            stereographicDifferential sign u (Pi.single b 1) x)) =
          (chartScale u)⁻¹ ^ 2 * ∑ x,
            stereographicDifferential sign u (Pi.single a 1) x *
            stereographicDifferential sign u (Pi.single b 1) x
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      rw [dot_stereographicDifferential hsign]
      have hs : chartScale u ≠ 0 := ne_of_gt (chartScale_pos u)
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_mul]
      simp only [one_mul, dot]
      by_cases hab : a = b
      · subst b
        rw [if_pos rfl]
        change Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a 1 = 1
        simp
      · rw [if_neg (Fin.castSucc_inj.not.mpr hab)]
        change Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b 1 = 0
        simp [hab]


/-- The chart frame, bundled in Euclidean space. -/
def stereographicEuclideanFrame {d : ℕ} (sign : ℝ) (u : Fin d → ℝ)
    (j : Fin (d + 1)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (stereographicFrame sign u j)

theorem orthonormal_stereographicEuclideanFrame {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    Orthonormal ℝ (stereographicEuclideanFrame sign u) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  simpa [stereographicEuclideanFrame, dot, RCLike.inner_apply, conj_trivial, mul_comm] using
    dot_stereographicFrame hsign u i j

/-- The orthonormal basis adapted to the stereographic chart. -/
def stereographicOrthonormalBasis {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  OrthonormalBasis.mk (orthonormal_stereographicEuclideanFrame hsign u)
    (LinearIndependent.span_eq_top_of_card_eq_finrank'
      (orthonormal_stereographicEuclideanFrame hsign u).linearIndependent
      (by simp)).ge

@[simp]
theorem stereographicOrthonormalBasis_apply {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (j : Fin (d + 1)) :
    stereographicOrthonormalBasis hsign u j = stereographicEuclideanFrame sign u j := by
  simp [stereographicOrthonormalBasis]

/-- The ambient orthogonal map taking the standard frame to the frame adapted to `u`. -/
def stereographicRotation {d : ℕ} {sign : ℝ} (hsign : sign ^ 2 = 1)
    (u : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).equiv
    (stereographicOrthonormalBasis hsign u) (Equiv.refl _)

@[simp]
theorem stereographicRotation_basisFun {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (j : Fin (d + 1)) :
    stereographicRotation hsign u (EuclideanSpace.basisFun (Fin (d + 1)) ℝ j) =
      stereographicEuclideanFrame sign u j := by
  rw [stereographicRotation, OrthonormalBasis.equiv_apply_basis]
  exact stereographicOrthonormalBasis_apply hsign u j


@[simp]
theorem orthogonalPoint_stereographicRotation_polePoint {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) :
    orthogonalPoint (stereographicRotation hsign u) (polePoint d sign) =
      stereographic sign u := by
  funext k
  change stereographicRotation hsign u (WithLp.toLp 2 (polePoint d sign)) k =
    stereographic sign u k
  have hpole : WithLp.toLp 2 (polePoint d sign) =
      sign • EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [polePoint]
    · simp [polePoint]
  rw [hpole, map_smul, stereographicRotation_basisFun]
  simp only [stereographicEuclideanFrame, stereographicFrame_last]
  change sign * (sign * stereographic sign u k) = stereographic sign u k
  calc
    sign * (sign * stereographic sign u k) =
        sign ^ 2 * stereographic sign u k := by ring
    _ = stereographic sign u k := by rw [hsign]; ring

@[simp]
theorem orthogonalPoint_stereographicRotation_tangentBasis {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (i : Fin d) :
    orthogonalPoint (stereographicRotation hsign u) (Pi.single i.castSucc 1) =
      (chartScale u)⁻¹ • stereographicDifferential sign u (Pi.single i 1) := by
  funext k
  change stereographicRotation hsign u
      (WithLp.toLp 2 (Pi.single i.castSucc (1 : ℝ))) k = _
  have hbasis : WithLp.toLp 2 (Pi.single i.castSucc (1 : ℝ)) =
      EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc := by
    ext j
    by_cases hji : j = i.castSucc
    · subst j
      simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, Pi.single_apply, hji, (fun h : i.castSucc = j ↦ hji h.symm)]
  rw [hbasis, stereographicRotation_basisFun]
  simp [stereographicEuclideanFrame]

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
