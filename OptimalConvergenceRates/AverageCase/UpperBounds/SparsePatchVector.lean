import OptimalConvergenceRates.AverageCase.UpperBounds.GoodEventScalarFactorJets
import OptimalConvergenceRates.AverageCase.UpperBounds.FiniteVectorDerivatives

/-! Factor-count-free natural-scale bounds for the finite patch vector. -/

open Finset Set Filter Metric MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

def radialFinitePatchFactor {d D : ℕ} (G : Form (d + 1) D)
    (a beta0 t : ℝ) [Fintype (SphereLocalMinimum G)] :
    FinitePatchFactorIndex (SphereLocalMinimum G) d →
      (Fin (d + 1) → ℝ) → ℝ :=
  finitePatchFactor (sphereRadialExteriorFactor G a beta0 t)
    (spherePatchWeight G a t)
    (fun p ↦ centeredPolynomialRoot G.toMvPolynomial p.1)
    (sphereLocalQuadraticFactor G)

theorem sum_norm_iteratedFDeriv_radialFinitePatchFactor
    {d D j : ℕ} (G : Form (d + 1) D) (a beta0 t : ℝ)
    [Fintype (SphereLocalMinimum G)] (x : Fin (d + 1) → ℝ) :
    ∑ s : FinitePatchFactorIndex (SphereLocalMinimum G) d,
        ‖iteratedFDeriv ℝ j (radialFinitePatchFactor G a beta0 t s) x‖ =
      ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ +
      ∑ p : SphereLocalMinimum G,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            centeredPolynomialRoot G.toMvPolynomial p.1) x‖ +
      ∑ p : SphereLocalMinimum G, ∑ r : Fin d,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            sphereLocalQuadraticFactor G p r y) x‖ := by
  unfold radialFinitePatchFactor
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  simp only [finitePatchFactor]
  rw [Finset.sum_add_distrib]
  ring

theorem spherePatchWeight_eventuallyEq_zero_of_dist_gt
    {d D : ℕ} (G : Form (d + 1) D) {a t : ℝ}
    (hat : 0 < a * t) (p : SphereLocalMinimum G)
    {x : Fin (d + 1) → ℝ} (hx : a * t < dist x p.1) :
    spherePatchWeight G a t p =ᶠ[𝓝 x] 0 := by
  have hcut := sphereLocalMinimumCutoff_eventuallyEq_zero_of_dist_gt G hat p hx
  filter_upwards [hcut] with y hy
  simp [spherePatchWeight, trigPatchWeight, hy]

theorem iteratedFDeriv_eq_zero_of_eventuallyEq_zero
    {m j : ℕ} {f : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hf : f =ᶠ[𝓝 x] 0) : iteratedFDeriv ℝ j f x = 0 := by
  rw [(hf.iteratedFDeriv ℝ j).self_of_nhds]
  simp

theorem radialFinitePatchFactor_eventuallyEq_zero_of_patchWeight
    {d D : ℕ} (G : Form (d + 1) D) (a beta0 t : ℝ)
    [Fintype (SphereLocalMinimum G)] (p : SphereLocalMinimum G)
    (r : Option (Fin d)) {x : Fin (d + 1) → ℝ}
    (hweight : spherePatchWeight G a t p =ᶠ[𝓝 x] 0) :
    radialFinitePatchFactor G a beta0 t (some (p, r)) =ᶠ[𝓝 x] 0 := by
  cases r with
  | none =>
      filter_upwards [hweight] with y hy
      simp [radialFinitePatchFactor, hy]
  | some r =>
      filter_upwards [hweight] with y hy
      simp [radialFinitePatchFactor, hy]

/-- At a sphere point, strict patch separation leaves at most the exterior coordinate and the
`d + 1` coordinates of one local patch.  Consequently the vector estimate is independent of
the total number of local minima. -/
theorem radialFinitePatchVector_naturalScale_sq
    {d D q : ℕ} {a beta0 t Aext Alocal : ℝ}
    (G : Form (d + 1) D) [Fintype (SphereLocalMinimum G)]
    (ha : 0 < a) (hbeta0 : 0 < beta0) (ht : 0 < t)
    (hsep : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      2 * a * t < dist p.1 r.1)
    (hext : ∀ x ∈ sphereSet (d + 1), ∀ j, j ≤ q →
      t ^ (3 * j) *
          ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 ≤
        Aext ^ 2)
    (hbase : ∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
      x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
      ∀ j, j ≤ q →
        t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            centeredPolynomialRoot G.toMvPolynomial p.1) x‖ ^ 2 ≤ Alocal ^ 2)
    (hlocal : ∀ (p : SphereLocalMinimum G) (r : Fin d)
      (x : Fin (d + 1) → ℝ),
      x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
      ∀ j, j ≤ q →
        t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            sphereLocalQuadraticFactor G p r y) x‖ ^ 2 ≤ Alocal ^ 2)
    (hAext : 0 ≤ Aext) (hAlocal : 0 ≤ Alocal)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ sphereSet (d + 1))
    (j : ℕ) (hj : j ≤ q) :
    t ^ (3 * j) *
        ‖iteratedFDeriv ℝ j
          (finiteEuclideanVector
            (fun i y ↦ radialFinitePatchFactor G a beta0 t
              ((Fintype.equivFin (FinitePatchFactorIndex (SphereLocalMinimum G) d)).symm i) y)) x‖ ^ 2 ≤
      (((d : ℝ) + 2) * max Aext Alocal) ^ 2 := by
  classical
  let family := radialFinitePatchFactor G a beta0 t
  let e := Fintype.equivFin (FinitePatchFactorIndex (SphereLocalMinimum G) d)
  let familyFin : Fin (Fintype.card (FinitePatchFactorIndex (SphereLocalMinimum G) d)) →
      (Fin (d + 1) → ℝ) → ℝ := fun i ↦ family (e.symm i)
  have hsmooth (s : FinitePatchFactorIndex (SphereLocalMinimum G) d) :
      ContDiff ℝ q (family s) := by
    dsimp [family, radialFinitePatchFactor]
    exact goodEvent_radialFinitePatchFactor_contDiff G hbeta0 ht s
  have hsmoothFin (i : Fin (Fintype.card (FinitePatchFactorIndex (SphereLocalMinimum G) d))) :
      ContDiff ℝ q (familyFin i) := hsmooth (e.symm i)
  have hvec := norm_iteratedFDeriv_finiteEuclideanVector_le_sum
    familyFin hsmoothFin hj x
  have hvec' : ‖iteratedFDeriv ℝ j
      (finiteEuclideanVector (fun i y ↦ familyFin i y)) x‖ ≤
      ∑ s, ‖iteratedFDeriv ℝ j (family s) x‖ := by
    calc
      _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (familyFin i) x‖ := hvec
      _ = ∑ s, ‖iteratedFDeriv ℝ j (family s) x‖ := by
        exact e.symm.sum_comp (fun s ↦ ‖iteratedFDeriv ℝ j (family s) x‖)
  let A0 : ℝ := max Aext Alocal
  have hA0 : 0 ≤ A0 := hAext.trans (le_max_left _ _)
  have hext0 : t ^ (3 * j) *
      ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 ≤
        A0 ^ 2 := (hext x hx j hj).trans
      ((sq_le_sq₀ hAext hA0).2 (le_max_left _ _))
  have hat : 0 < a * t := mul_pos ha ht
  have hsumExpansion := sum_norm_iteratedFDeriv_radialFinitePatchFactor
    (j := j) G a beta0 t x
  by_cases hnear : ∃ p : SphereLocalMinimum G, dist x p.1 ≤ a * t
  · obtain ⟨p, hp⟩ := hnear
    have hzeroOther (r : SphereLocalMinimum G) (hrp : r ≠ p) :
        spherePatchWeight G a t r =ᶠ[𝓝 x] 0 := by
      have hcutzero := otherCutoff_eventuallyEq_zero_of_closedBall
        G hat hsep p r hrp hp
      filter_upwards [hcutzero] with y hy
      simp [spherePatchWeight, trigPatchWeight, hy]
    have hbaseSum :
        ∑ r : SphereLocalMinimum G,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ spherePatchWeight G a t r y *
              centeredPolynomialRoot G.toMvPolynomial r.1) x‖ =
        ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            centeredPolynomialRoot G.toMvPolynomial p.1) x‖ := by
      rw [Finset.sum_eq_single p]
      · intro r _hr hrp
        have hz := radialFinitePatchFactor_eventuallyEq_zero_of_patchWeight
          G a beta0 t r none (hzeroOther r hrp)
        have hd0 := iteratedFDeriv_eq_zero_of_eventuallyEq_zero (j := j) hz
        change iteratedFDeriv ℝ j (fun y ↦ spherePatchWeight G a t r y *
          centeredPolynomialRoot G.toMvPolynomial r.1) x = 0 at hd0
        simpa using congrArg norm hd0
      · simp
    have hlocalSum :
        ∑ r : SphereLocalMinimum G, ∑ k : Fin d,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ spherePatchWeight G a t r y *
              sphereLocalQuadraticFactor G r k y) x‖ =
        ∑ k : Fin d, ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            sphereLocalQuadraticFactor G p k y) x‖ := by
      rw [Finset.sum_eq_single p]
      · intro r _hr hrp
        apply Finset.sum_eq_zero
        intro k _hk
        have hz := radialFinitePatchFactor_eventuallyEq_zero_of_patchWeight
          G a beta0 t r (some k) (hzeroOther r hrp)
        have hd0 := iteratedFDeriv_eq_zero_of_eventuallyEq_zero (j := j) hz
        change iteratedFDeriv ℝ j (fun y ↦ spherePatchWeight G a t r y *
          sphereLocalQuadraticFactor G r k y) x = 0 at hd0
        simpa using congrArg norm hd0
      · simp
    let active : Option (Option (Fin d)) → ℝ
      | none => ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖
      | some none => ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            centeredPolynomialRoot G.toMvPolynomial p.1) x‖
      | some (some r) => ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            sphereLocalQuadraticFactor G p r y) x‖
    have hsumEq : ∑ s, ‖iteratedFDeriv ℝ j (family s) x‖ = ∑ k, active k := by
      rw [hsumExpansion, hbaseSum, hlocalSum]
      rw [Fintype.sum_option]
      simp_rw [Fintype.sum_option]
      simp [active]
      ring
    have hactive (k : Option (Option (Fin d))) :
        t ^ (3 * j) * (active k) ^ 2 ≤ A0 ^ 2 := by
      cases k with
      | none => exact hext0
      | some r =>
          cases r with
          | none =>
              dsimp [active]
              exact (hbase p x hx hp j hj).trans
                ((sq_le_sq₀ hAlocal hA0).2 (le_max_right _ _))
          | some r =>
              dsimp [active]
              exact (hlocal p r x hx hp j hj).trans
                ((sq_le_sq₀ hAlocal hA0).2 (le_max_right _ _))
    have hactive0 (k : Option (Option (Fin d))) : 0 ≤ active k := by
      cases k with
      | none => simp [active]
      | some r => cases r <;> simp [active]
    have hsumSq := sq_sum_le_card_mul_sum_sq
      (s := Finset.univ) (f := active)
    have hscaledSum : t ^ (3 * j) * (∑ k, active k) ^ 2 ≤
        (((d : ℝ) + 2) * A0) ^ 2 := by
      calc
        t ^ (3 * j) * (∑ k, active k) ^ 2 ≤
            t ^ (3 * j) *
              ((Fintype.card (Option (Option (Fin d))) : ℕ) *
                ∑ k, (active k) ^ 2) := by
                  gcongr
                  simpa using hsumSq
        _ = ((d : ℝ) + 2) *
            ∑ k, (t ^ (3 * j) * (active k) ^ 2) := by
              simp_rw [Finset.mul_sum]
              simp
              ring
        _ ≤ ((d : ℝ) + 2) * ∑ _k : Option (Option (Fin d)), A0 ^ 2 := by
              gcongr with k
              exact hactive k
        _ = (((d : ℝ) + 2) * A0) ^ 2 := by
              simp
              ring
    calc
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (finiteEuclideanVector (fun i y ↦ familyFin i y)) x‖ ^ 2 ≤
          t ^ (3 * j) * (∑ s, ‖iteratedFDeriv ℝ j (family s) x‖) ^ 2 := by
            gcongr
      _ = t ^ (3 * j) * (∑ k, active k) ^ 2 := by rw [hsumEq]
      _ ≤ (((d : ℝ) + 2) * A0) ^ 2 := hscaledSum
  · push Not at hnear
    have hzero (p : SphereLocalMinimum G) :
        spherePatchWeight G a t p =ᶠ[𝓝 x] 0 :=
      spherePatchWeight_eventuallyEq_zero_of_dist_gt G hat p (hnear p)
    have hbaseSum :
        ∑ p : SphereLocalMinimum G,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ spherePatchWeight G a t p y *
              centeredPolynomialRoot G.toMvPolynomial p.1) x‖ = 0 := by
      apply Finset.sum_eq_zero
      intro p _hp
      have hz := radialFinitePatchFactor_eventuallyEq_zero_of_patchWeight
        G a beta0 t p none (hzero p)
      have hd0 := iteratedFDeriv_eq_zero_of_eventuallyEq_zero (j := j) hz
      change iteratedFDeriv ℝ j (fun y ↦ spherePatchWeight G a t p y *
        centeredPolynomialRoot G.toMvPolynomial p.1) x = 0 at hd0
      simpa using congrArg norm hd0
    have hlocalSum :
        ∑ p : SphereLocalMinimum G, ∑ r : Fin d,
          ‖iteratedFDeriv ℝ j
            (fun y ↦ spherePatchWeight G a t p y *
              sphereLocalQuadraticFactor G p r y) x‖ = 0 := by
      apply Finset.sum_eq_zero
      intro p _hp
      apply Finset.sum_eq_zero
      intro r _hr
      have hz := radialFinitePatchFactor_eventuallyEq_zero_of_patchWeight
        G a beta0 t p (some r) (hzero p)
      have hd0 := iteratedFDeriv_eq_zero_of_eventuallyEq_zero (j := j) hz
      change iteratedFDeriv ℝ j (fun y ↦ spherePatchWeight G a t p y *
        sphereLocalQuadraticFactor G p r y) x = 0 at hd0
      simpa using congrArg norm hd0
    have hsumEq : ∑ s, ‖iteratedFDeriv ℝ j (family s) x‖ =
        ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ := by
      rw [hsumExpansion, hbaseSum, hlocalSum]
      ring
    calc
      t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (finiteEuclideanVector (fun i y ↦ familyFin i y)) x‖ ^ 2 ≤
          t ^ (3 * j) * (∑ s, ‖iteratedFDeriv ℝ j (family s) x‖) ^ 2 := by
            gcongr
      _ = t ^ (3 * j) *
          ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 := by
            rw [hsumEq]
      _ ≤ A0 ^ 2 := hext0
      _ ≤ (((d : ℝ) + 2) * A0) ^ 2 := by
        apply (sq_le_sq₀ hA0 (mul_nonneg (by positivity) hA0)).2
        nlinarith

end OptimalConvergenceRates.AverageCase.UpperBounds
