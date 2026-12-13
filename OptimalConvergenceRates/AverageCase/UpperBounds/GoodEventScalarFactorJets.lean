import OptimalConvergenceRates.AverageCase.UpperBounds.QuantitativePatchSystemClosedSupport
import OptimalConvergenceRates.AverageCase.UpperBounds.RadialPatchFactors

/-! Uniform scalar natural-scale jets for every factor in the good-event patch family. -/

open Finset Set Filter Metric MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem radialExteriorFactor_naturalScale_sq
    {d D q : ℕ} {a beta0 t Bext Aroot : ℝ}
    (G : Form (d + 1) D) (hunit : G.bwNorm = 1)
    [Fintype (SphereLocalMinimum G)]
    (ha : 0 < a) (hbeta0 : 0 < beta0) (ht : 0 < t) (ht1 : t ≤ 1)
    (hdisjoint : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      ∀ x : Fin (d + 1) → ℝ,
        sphereLocalMinimumCutoff G a t p x = 0 ∨
          sphereLocalMinimumCutoff G a t r x = 0)
    (hgap : ∀ x ∈ sphereSet (d + 1),
      (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
      beta0 * t ^ 3 ≤ centeredFormEvaluation G x)
    (hweight : ∀ x : Fin (d + 1) → ℝ,
      HasScaledJetBoundAt q t Bext (sphereExteriorWeight G a t) x)
    (hAroot : 0 ≤ Aroot)
    (hroot : ∀ x, x ∈ sphereSet (d + 1) →
      beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x →
      ∀ j, j ≤ q →
        t ^ (3 * j) *
            ‖iteratedFDeriv ℝ j (centeredCompactRadialRoot G beta0 t) x‖ ^ 2 ≤
          Aroot ^ 2)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ sphereSet (d + 1)) :
    ∀ j, j ≤ q →
      t ^ (3 * j) *
          ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 ≤
        (((q : ℝ) + 1) * (2 : ℝ) ^ q * Bext * Aroot) ^ 2 := by
  intro j hj
  by_cases houtside : ∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1
  · have hxgap : beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x := by
      rw [centeredCompactRadialEvaluation_eq_on_sphere G hx]
      exact hgap x hx houtside
    unfold sphereRadialExteriorFactor
    exact naturalScale_mul_of_scaledJet ht1 (hweight x)
      (centeredCompactRadialRoot_contDiff G hbeta0 ht) hAroot
      (hroot x hx hxgap) j hj
  · push Not at houtside
    obtain ⟨p, hp⟩ := houtside
    have hnhds : {y : Fin (d + 1) → ℝ | dist y p.1 < (a * t) / 2} ∈ 𝓝 x :=
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hp
    have hwzero : sphereExteriorWeight G a t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hnhds] with y hy
      exact sphereExteriorWeight_eq_zero_of_core G ha ht hdisjoint p y hy.le
    have hfzero : sphereRadialExteriorFactor G a beta0 t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hwzero] with y hy
      simp [sphereRadialExteriorFactor, hy]
    rw [(hfzero.iteratedFDeriv ℝ j).self_of_nhds]
    simp
    positivity

/-- All scalar patch factors have deterministic natural-scale budgets.  The local budgets are
valid on the full closed support ball, which includes the flat outer boundary of the bump. -/
theorem exists_uniform_goodEvent_scalarFactorJets
    {d D : ℕ} (hd : 2 ≤ d) (q : ℕ) :
    ∃ a beta0 Aext Alocal : ℝ,
      0 < a ∧ 0 < beta0 ∧ 0 < Aext ∧ 0 < Alocal ∧
      ∀ (G : Form (d + 1) D) (t : ℝ)
        (inst : Fintype (SphereLocalMinimum G)),
        G.bwNorm = 1 → GoodAtScale G t → 0 < t → t ≤ 1 →
        (∀ (p r : SphereLocalMinimum G), p ≠ r →
          2 * a * t < dist p.1 r.1) ∧
        (∀ (p r : SphereLocalMinimum G), p ≠ r →
          ∀ x : Fin (d + 1) → ℝ,
            sphereLocalMinimumCutoff G a t p x = 0 ∨
              sphereLocalMinimumCutoff G a t r x = 0) ∧
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          x ∈ sphereSet (d + 1) →
          sphereLocalMinimumCutoff G a t p x ≠ 0 →
          centeredPolynomialRoot G.toMvPolynomial p.1 ^ 2 +
              ∑ r : Fin d, sphereLocalQuadraticFactor G p r x ^ 2 =
            centeredFormEvaluation G x) ∧
        (∀ x ∈ sphereSet (d + 1),
          (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
          beta0 * t ^ 3 ≤ centeredFormEvaluation G x) ∧
        (∀ x ∈ sphereSet (d + 1), ∀ j, j ≤ q →
          t ^ (3 * j) *
              ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 ≤
            Aext ^ 2) ∧
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
          ∀ j, j ≤ q →
            t ^ (3 * j) * ‖iteratedFDeriv ℝ j
              (fun y ↦ spherePatchWeight G a t p y *
                centeredPolynomialRoot G.toMvPolynomial p.1) x‖ ^ 2 ≤ Alocal ^ 2) ∧
        (∀ (p : SphereLocalMinimum G) (r : Fin d)
          (x : Fin (d + 1) → ℝ),
          x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
          ∀ j, j ≤ q →
            t ^ (3 * j) * ‖iteratedFDeriv ℝ j
              (fun y ↦ spherePatchWeight G a t p y *
                sphereLocalQuadraticFactor G p r y) x‖ ^ 2 ≤ Alocal ^ 2) := by
  have hdpos : 0 < d := by omega
  obtain ⟨a, Bcut, Blocal, ha, _ha16, hBcut, hBlocal, hpatch⟩ :=
    exists_uniform_goodEvent_quantitativePatchSystem_closedSupport (D := D) hdpos q
  obtain ⟨Bpatch, Bext, hBpatch, hBext, hweights⟩ :=
    exists_patchWeight_jet_budgets q hBcut.le
  let beta0 : ℝ := (a / (8 * (d : ℝ))) ^ 2
  have hbeta0 : 0 < beta0 := by
    dsimp [beta0]
    positivity
  obtain ⟨Aroot, hAroot, hroot⟩ :=
    exists_centeredCompactRadialRoot_naturalJetBudget (D := D)
      (n := d + 1) (by omega) q hbeta0
  let Aext : ℝ := ((q : ℝ) + 1) * (2 : ℝ) ^ q * Bext * Aroot
  have hAext : 0 < Aext := by
    dsimp [Aext]
    positivity
  let Mbase : ℝ := 2 * Form.coefficientRadiusBound (d + 1) D + 1
  have hMbase : 0 < Mbase := by
    dsimp [Mbase]
    linarith [Form.coefficientRadiusBound_pos (d + 1) D]
  let Bbase : ℝ := (2 : ℝ) ^ q * Bpatch * Mbase
  let Bquad : ℝ := (2 : ℝ) ^ q * Bpatch * Blocal
  let Alocal : ℝ := max Bbase Bquad + 1
  have hBbase : 0 < Bbase := by dsimp [Bbase]; positivity
  have hBquad : 0 < Bquad := by dsimp [Bquad]; positivity
  have hAlocal : 0 < Alocal := by
    dsimp [Alocal]
    linarith [le_max_left Bbase Bquad]
  refine ⟨a, beta0, Aext, Alocal, ha, hbeta0, hAext, hAlocal, ?_⟩
  intro G t inst hunit hgood ht ht1
  letI : Fintype (SphereLocalMinimum G) := inst
  obtain ⟨hcut, hsep, hdisjoint, hlocalExact, hlocalJets, hgap⟩ :=
    hpatch G t hunit hgood ht ht1
  obtain ⟨hpatchWeight, hextWeight⟩ := hweights G ha ht hsep hcut
  have hgap' : ∀ x ∈ sphereSet (d + 1),
      (∀ p : SphereLocalMinimum G, (a * t) / 2 ≤ dist x p.1) →
      beta0 * t ^ 3 ≤ centeredFormEvaluation G x := by
    simpa [beta0] using hgap
  have hrootG : ∀ x, x ∈ sphereSet (d + 1) →
      beta0 * t ^ 3 ≤ centeredCompactRadialEvaluation G x →
      ∀ j, j ≤ q →
        t ^ (3 * j) *
            ‖iteratedFDeriv ℝ j (centeredCompactRadialRoot G beta0 t) x‖ ^ 2 ≤
          Aroot ^ 2 := hroot G hunit ht ht1
  have hext : ∀ x ∈ sphereSet (d + 1), ∀ j, j ≤ q →
      t ^ (3 * j) *
          ‖iteratedFDeriv ℝ j (sphereRadialExteriorFactor G a beta0 t) x‖ ^ 2 ≤
        Aext ^ 2 := by
    intro x hx j hj
    exact radialExteriorFactor_naturalScale_sq G hunit ha hbeta0 ht ht1
      hdisjoint hgap' hextWeight hAroot.le hrootG x hx j hj
  have hbaseValue (p : SphereLocalMinimum G) :
      ‖centeredPolynomialRoot G.toMvPolynomial p.1‖ ≤ Mbase := by
    let c := centeredPolynomialRoot G.toMvPolynomial p.1
    have hc0 : 0 ≤ c := by dsimp [c, centeredPolynomialRoot]; exact Real.sqrt_nonneg _
    have hcsq : c ^ 2 ≤ 2 * Form.coefficientRadiusBound (d + 1) D := by
      rw [centeredPolynomialRoot_sq G.toMvPolynomial p.1 p.2.1]
      exact centeredForm_eval_le_two_coefficientRadiusBound (by omega) G hunit ⟨p.1, p.2.1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hc0]
    dsimp [Mbase]
    nlinarith [sq_nonneg (c - 1)]
  have hbase : ∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
      x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
      ∀ j, j ≤ q →
        t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            centeredPolynomialRoot G.toMvPolynomial p.1) x‖ ^ 2 ≤ Alocal ^ 2 := by
    intro p x _hx _hdist j hj
    have hc := hasScaledJetBoundAt_const (q := q) (x := x) ht hMbase.le (hbaseValue p)
    have hprod := (hpatchWeight p x).mul hc
    have hmono := hprod.mono_budget (show Bbase ≤ Alocal by
      dsimp [Alocal]
      linarith [le_max_left Bbase Bquad])
    exact hmono.naturalScale_sq ht1 j hj
  have hquad : ∀ (p : SphereLocalMinimum G) (r : Fin d)
      (x : Fin (d + 1) → ℝ),
      x ∈ sphereSet (d + 1) → dist x p.1 ≤ a * t →
      ∀ j, j ≤ q →
        t ^ (3 * j) * ‖iteratedFDeriv ℝ j
          (fun y ↦ spherePatchWeight G a t p y *
            sphereLocalQuadraticFactor G p r y) x‖ ^ 2 ≤ Alocal ^ 2 := by
    intro p r x hx hdist j hj
    have hprod := (hpatchWeight p x).mul (hlocalJets p r x hx hdist)
    have hmono := hprod.mono_budget (show Bquad ≤ Alocal by
      dsimp [Alocal]
      linarith [le_max_right Bbase Bquad])
    exact hmono.naturalScale_sq ht1 j hj
  exact ⟨hsep, hdisjoint, hlocalExact, hgap', hext, hbase, hquad⟩

end OptimalConvergenceRates.AverageCase.UpperBounds
