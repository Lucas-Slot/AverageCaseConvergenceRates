import Mathlib.Analysis.Calculus.Deriv.Inv
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartJets

/-!
# Explicit differential of the rational sphere charts

The actual Fréchet differential of stereographic projection has the displayed rational
formula below and is conformal with scale `chartScale`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

/-- The explicit directional derivative of a stereographic chart. -/
def stereographicTangent {d : ℕ} (sign : ℝ) (u v : Fin d → ℝ) :
    Fin (d + 1) → ℝ :=
  fun i ↦ if h : i.val < d then
    chartScale u * v ⟨i.val, h⟩ - chartScale u ^ 2 * u ⟨i.val, h⟩ * dot u v
  else
    -sign * chartScale u ^ 2 * dot u v

theorem stereographicDifferential_apply_eq_tangent {d : ℕ}
    (sign : ℝ) (u v : Fin d → ℝ) :
    stereographicDifferential sign u v = stereographicTangent sign u v := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v) using 1
    all_goals simp
  have hstereo : HasDerivAt
      (fun t : ℝ ↦ stereographic sign (u + t • v))
      (stereographicDifferential sign u v) 0 := by
    convert (hasFDerivAt_stereographic sign u).comp_hasDerivAt_of_eq 0 hline (by simp) using 1
    rfl
  funext i
  have hactual : HasDerivAt
      (fun t : ℝ ↦ stereographic sign (u + t • v) i)
      (stereographicDifferential sign u v i) 0 := by
    convert (hasFDerivAt_apply i (stereographic sign u)).comp_hasDerivAt_of_eq 0 hstereo
      (by simp) using 1 <;> rfl
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j, (u j + t * v j) ^ 2)
      (2 * dot u v) 0 := by
    convert HasDerivAt.sum (u := Finset.univ)
      (fun j _ ↦ ((hasDerivAt_const (x := (0 : ℝ)) (u j)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (v j))).pow 2) using 1
    · ext t
      simp
    · rw [dot, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp
      ring
  have hden : HasDerivAt
      (fun t : ℝ ↦ chartDenominator (u + t • v))
      (2 * dot u v) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).add hsum using 1
    · ext t
      simp [chartDenominator, Pi.add_apply, Pi.smul_apply]
    · simp
  have hden_ne : chartDenominator u ≠ 0 := ne_of_gt (chartDenominator_pos u)
  unfold stereographicTangent
  split_ifs with hi
  · have hnum : HasDerivAt
        (fun t : ℝ ↦ 2 * (u ⟨i.val, hi⟩ + t * v ⟨i.val, hi⟩))
        (2 * v ⟨i.val, hi⟩) 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (u ⟨i.val, hi⟩)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (v ⟨i.val, hi⟩))).const_mul 2 using 1
      all_goals simp
    have hexplicit := hnum.div hden (by simpa using hden_ne)
    have hexplicit' := hexplicit.congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ stereographic sign (u + t • v) i)
      (Filter.Eventually.of_forall fun t ↦ by
        simp [stereographic, hi, Pi.add_apply, Pi.smul_apply])
    have heq := hactual.unique hexplicit'
    rw [heq]
    simp only [zero_smul, add_zero]
    unfold chartScale chartDenominator
    field_simp
    ring_nf
  · have hnum : HasDerivAt
        (fun t : ℝ ↦ sign * (1 - ∑ j, (u j + t * v j) ^ 2))
        (-sign * (2 * dot u v)) 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).sub hsum).const_mul sign using 1
      all_goals simp
    have hexplicit := hnum.div hden (by simpa using hden_ne)
    have hexplicit' := hexplicit.congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ stereographic sign (u + t • v) i)
      (Filter.Eventually.of_forall fun t ↦ by
        simp [stereographic, hi, Pi.add_apply, Pi.smul_apply])
    have heq := hactual.unique hexplicit'
    rw [heq]
    simp only [zero_smul, add_zero]
    unfold chartScale chartDenominator
    field_simp
    ring_nf


@[simp]
theorem stereographicTangent_castSucc {d : ℕ} (sign : ℝ)
    (u v : Fin d → ℝ) (i : Fin d) :
    stereographicTangent sign u v i.castSucc =
      chartScale u * v i - chartScale u ^ 2 * u i * dot u v := by
  simp [stereographicTangent]

@[simp]
theorem stereographicTangent_last {d : ℕ} (sign : ℝ)
    (u v : Fin d → ℝ) :
    stereographicTangent sign u v (Fin.last d) =
      -sign * chartScale u ^ 2 * dot u v := by
  simp [stereographicTangent]

/-- Stereographic coordinates are conformal: their directional derivatives scale the
Euclidean inner product by `chartScale u ^ 2`. -/
theorem dot_stereographicDifferential {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u v w : Fin d → ℝ) :
    dot (stereographicDifferential sign u v)
        (stereographicDifferential sign u w) =
      chartScale u ^ 2 * dot v w := by
  rw [stereographicDifferential_apply_eq_tangent,
    stereographicDifferential_apply_eq_tangent]
  unfold dot
  rw [Fin.sum_univ_castSucc]
  simp only [stereographicTangent_castSucc, stereographicTangent_last]
  let a := chartScale u
  let S := ∑ i, u i ^ 2
  let c := dot u v
  let e := dot u w
  have hscale : a * (1 + S) = 2 := by
    dsimp [a, S]
    rw [chartScale]
    field_simp [ne_of_gt (chartDenominator_pos u)]
    rfl
  have huv : ∑ i, u i * v i = c := by rfl
  have huw : ∑ i, u i * w i = e := by rfl
  have huu : ∑ i, u i * u i = S := by
    dsimp [S]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hvw : ∑ i, v i * w i = dot v w := by rfl
  change (∑ i, (a * v i - a ^ 2 * u i * c) *
      (a * w i - a ^ 2 * u i * e)) +
      (-sign * a ^ 2 * c) * (-sign * a ^ 2 * e) =
    a ^ 2 * dot v w
  ring_nf
  have h₁ : ∑ x, a ^ 2 * v x * w x = a ^ 2 * dot v w := by
    calc
      ∑ x, a ^ 2 * v x * w x = ∑ x, a ^ 2 * (v x * w x) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a ^ 2 * ∑ x, v x * w x := (Finset.mul_sum ..).symm
      _ = a ^ 2 * dot v w := by rw [hvw]
  have h₂ : ∑ x, a ^ 3 * v x * u x * e = a ^ 3 * e * c := by
    calc
      ∑ x, a ^ 3 * v x * u x * e = a ^ 3 * e * ∑ x, u x * v x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a ^ 3 * e * c := by rw [huv]
  have h₃ : ∑ x, a ^ 3 * u x * c * w x = a ^ 3 * c * e := by
    calc
      ∑ x, a ^ 3 * u x * c * w x = a ^ 3 * c * ∑ x, u x * w x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a ^ 3 * c * e := by rw [huw]
  have h₄ : ∑ x, a ^ 4 * u x ^ 2 * c * e = a ^ 4 * c * e * S := by
    calc
      ∑ x, a ^ 4 * u x ^ 2 * c * e = a ^ 4 * c * e * ∑ x, u x * u x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a ^ 4 * c * e * S := by rw [huu]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, h₁, h₂, h₃, h₄, hsign]
  have hcancel : a ^ 4 * c * e * (1 + S) = 2 * a ^ 3 * c * e := by
    calc
      a ^ 4 * c * e * (1 + S) = (a * (1 + S)) * (a ^ 3 * c * e) := by ring
      _ = 2 * (a ^ 3 * c * e) := by rw [hscale]
      _ = 2 * a ^ 3 * c * e := by ring
  calc
    a ^ 4 * c * e * 1 +
        (a ^ 2 * dot v w - a ^ 3 * e * c - a ^ 3 * c * e + a ^ 4 * c * e * S) =
      a ^ 2 * dot v w + (a ^ 4 * c * e * (1 + S) - 2 * a ^ 3 * c * e) := by ring
    _ = a ^ 2 * dot v w := by rw [hcancel]; ring

theorem euclideanNorm_stereographicDifferential {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u v : Fin d → ℝ) :
    euclideanNorm (stereographicDifferential sign u v) =
      chartScale u * euclideanNorm v := by
  unfold euclideanNorm
  rw [show ∑ i, stereographicDifferential sign u v i ^ 2 =
      chartScale u ^ 2 * ∑ i, v i ^ 2 by
    simpa [dot, pow_two] using dot_stereographicDifferential hsign u v v]
  rw [Real.sqrt_mul (sq_nonneg (chartScale u)), Real.sqrt_sq_eq_abs,
    abs_of_pos (chartScale_pos u)]


/-- Explicit inverse chart direction associated to an ambient tangent vector. -/
def stereographicTangentInverse {d : ℕ} (sign : ℝ) (u : Fin d → ℝ)
    (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ (z i.castSucc - sign * u i * z (Fin.last d)) / chartScale u

/-- The stereographic differential is onto the tangent space of the sphere. -/
theorem stereographicDifferential_tangentInverse {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (z : Fin (d + 1) → ℝ)
    (hz : dot (stereographic sign u) z = 0) :
    stereographicDifferential sign u (stereographicTangentInverse sign u z) = z := by
  let a := chartScale u
  let S := ∑ i, u i ^ 2
  let L := z (Fin.last d)
  let U := ∑ i, u i * z i.castSucc
  have ha : 0 < a := chartScale_pos u
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hscale : a * (1 + S) = 2 := by
    dsimp [a, S]
    rw [chartScale]
    field_simp [ne_of_gt (chartDenominator_pos u)]
    rfl
  have hcast (i : Fin d) :
      stereographic sign u i.castSucc = a * u i := by
    simp only [stereographic_castSucc]
    dsimp [a]
    rw [chartScale]
    ring
  have hlast :
      stereographic sign u (Fin.last d) = sign * a * (1 - S) / 2 := by
    simp only [stereographic_last]
    dsimp [a, S]
    rw [chartScale]
    field_simp [ne_of_gt (chartDenominator_pos u)]
  have hfactor : a * (U + sign * (1 - S) / 2 * L) = 0 := by
    calc
      a * (U + sign * (1 - S) / 2 * L) =
          dot (stereographic sign u) z := by
        unfold dot
        rw [Fin.sum_univ_castSucc]
        simp_rw [hcast]
        rw [hlast]
        rw [show ∑ x, a * u x * z x.castSucc = a * U by
          dsimp [U]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring]
        ring
      _ = 0 := hz
  have hinner : U + sign * (1 - S) / 2 * L = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left ha_ne
  have hU : U = -sign * (1 - S) / 2 * L := by linarith
  have hsum :
      ∑ i, u i * (z i.castSucc - sign * u i * L) = U - sign * S * L := by
    calc
      ∑ i, u i * (z i.castSucc - sign * u i * L) =
          ∑ i, (u i * z i.castSucc - sign * u i ^ 2 * L) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, u i * z i.castSucc - ∑ i, sign * u i ^ 2 * L := by
        rw [Finset.sum_sub_distrib]
      _ = U - sign * S * L := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hnum : U - sign * S * L = -sign * L / a := by
    apply (eq_div_iff ha_ne).2
    rw [hU]
    calc
      (-sign * (1 - S) / 2 * L - sign * S * L) * a =
          -sign * L * (a * (1 + S)) / 2 := by ring
      _ = -sign * L := by rw [hscale]; ring
  have hdot : dot u (stereographicTangentInverse sign u z) = -sign * L / a ^ 2 := by
    unfold dot stereographicTangentInverse
    change (∑ i, u i * ((z i.castSucc - sign * u i * L) / a)) =
      -sign * L / a ^ 2
    rw [show (∑ i, u i * ((z i.castSucc - sign * u i * L) / a)) =
        ∑ i, (u i * (z i.castSucc - sign * u i * L)) / a by
      apply Finset.sum_congr rfl
      intro i _
      ring]
    rw [← Finset.sum_div, hsum, hnum]
    field_simp [ha_ne]
  rw [stereographicDifferential_apply_eq_tangent]
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [stereographicTangent_last, hdot]
    dsimp [L, a]
    field_simp [ne_of_gt (chartScale_pos u)]
    rw [hsign]
    ring
  · rw [stereographicTangent_castSucc, hdot]
    unfold stereographicTangentInverse
    dsimp [a, L]
    field_simp [ne_of_gt (chartScale_pos u)]
    ring


/-- Unit chart direction corresponding to an ambient unit tangent vector. -/
def stereographicUnitDirection {d : ℕ} (sign : ℝ) (u : Fin d → ℝ)
    (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun i ↦ chartScale u * stereographicTangentInverse sign u z i

theorem stereographicDifferential_unitDirection {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (z : Fin (d + 1) → ℝ)
    (hz : dot (stereographic sign u) z = 0) :
    stereographicDifferential sign u (stereographicUnitDirection sign u z) =
      fun i ↦ chartScale u * z i := by
  change stereographicDifferential sign u
      (chartScale u • stereographicTangentInverse sign u z) =
    chartScale u • z
  rw [map_smul, stereographicDifferential_tangentInverse hsign u z hz]

theorem euclideanNorm_stereographicUnitDirection {d : ℕ} {sign : ℝ}
    (hsign : sign ^ 2 = 1) (u : Fin d → ℝ) (z : Fin (d + 1) → ℝ)
    (hz : dot (stereographic sign u) z = 0) (hznorm : euclideanNorm z = 1) :
    euclideanNorm (stereographicUnitDirection sign u z) = 1 := by
  have hdiff := euclideanNorm_stereographicDifferential hsign u
    (stereographicTangentInverse sign u z)
  rw [stereographicDifferential_tangentInverse hsign u z hz] at hdiff
  calc
    euclideanNorm (stereographicUnitDirection sign u z) =
        |chartScale u| * euclideanNorm (stereographicTangentInverse sign u z) := by
      exact euclideanNorm_const_mul _ _
    _ = chartScale u * euclideanNorm (stereographicTangentInverse sign u z) := by
      rw [abs_of_pos (chartScale_pos u)]
    _ = euclideanNorm z := hdiff.symm
    _ = 1 := hznorm

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
