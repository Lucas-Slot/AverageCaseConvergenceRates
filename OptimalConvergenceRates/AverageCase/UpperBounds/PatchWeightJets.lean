import OptimalConvergenceRates.AverageCase.UpperBounds.QuantitativePatchSystem

/-! Scale-aware jets of local and exterior trigonometric patch weights. -/

open Finset Set Filter Metric
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan QuarticConvergence SphereBallTransfers

theorem exists_trigCosWeight_jet_budget (q : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {t : ℝ} {f : E → ℝ} {x : E},
      HasScaledJetBoundAt q t M f x → f x ∈ Set.Icc 0 1 →
      HasScaledJetBoundAt q t B (fun y ↦ Real.cos ((Real.pi / 2) * f y)) x := by
  obtain ⟨C, hC, hCbound⟩ :=
    exists_uniform_scalar_jet_bound_on_Icc q
      (show ContDiff ℝ q (fun y : ℝ ↦ Real.cos ((Real.pi / 2) * y)) by fun_prop) 0 1
  let B0 : ℝ := (Nat.factorial q : ℝ) * C * (M + 1) ^ q
  let B : ℝ := B0 + 1
  have hB0 : 0 ≤ B0 := by
    dsimp [B0]
    exact mul_nonneg (mul_nonneg (by positivity) hC.le) (pow_nonneg (by linarith) q)
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro E _ _ t f x hf hx
  have hjet := hf.comp_scalar_of_Icc
    (show ContDiff ℝ q (fun y : ℝ ↦ Real.cos ((Real.pi / 2) * y)) by fun_prop)
    hx hC.le hCbound
  exact hjet.mono_budget (by dsimp [B, B0]; linarith)

theorem sphereLocalMinimumCutoff_eventuallyEq_zero_of_dist_gt
    {d D : ℕ} (G : Form (d + 1) D) {a t : ℝ}
    (hat : 0 < a * t) (p : SphereLocalMinimum G)
    {x : Fin (d + 1) → ℝ} (hx : a * t < dist x p.1) :
    sphereLocalMinimumCutoff G a t p =ᶠ[𝓝 x] 0 := by
  have hnhds : {y : Fin (d + 1) → ℝ | a * t < dist y p.1} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hx
  filter_upwards [hnhds] with y hy
  exact scaledPatchCutoff_eq_zero _ hat p.1 y hy.le

theorem otherCutoff_eventuallyEq_zero_of_closedBall
    {d D : ℕ} (G : Form (d + 1) D) {a t : ℝ}
    (hat : 0 < a * t)
    (hsep : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      2 * a * t < dist p.1 r.1)
    (p r : SphereLocalMinimum G) (hpr : r ≠ p)
    {x : Fin (d + 1) → ℝ} (hx : dist x p.1 ≤ a * t) :
    sphereLocalMinimumCutoff G a t r =ᶠ[𝓝 x] 0 := by
  have htriangle : dist p.1 r.1 ≤ dist p.1 x + dist x r.1 := dist_triangle _ _ _
  have hxr : a * t < dist x r.1 := by
    have hpx : dist p.1 x ≤ a * t := by simpa [dist_comm] using hx
    have hfar := hsep p r hpr.symm
    linarith
  exact sphereLocalMinimumCutoff_eventuallyEq_zero_of_dist_gt G hat r hxr

theorem sphereExteriorWeight_eventuallyEq_cos
    {d D : ℕ} (G : Form (d + 1) D) {a t : ℝ}
    (hat : 0 < a * t) [Fintype (SphereLocalMinimum G)]
    (hsep : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      2 * a * t < dist p.1 r.1)
    (p : SphereLocalMinimum G) {x : Fin (d + 1) → ℝ}
    (hx : dist x p.1 ≤ a * t) :
    sphereExteriorWeight G a t =ᶠ[𝓝 x]
      (fun y ↦ Real.cos ((Real.pi / 2) * sphereLocalMinimumCutoff G a t p y)) := by
  have hzero : ∀ r : SphereLocalMinimum G, r ≠ p →
      sphereLocalMinimumCutoff G a t r =ᶠ[𝓝 x] 0 := by
    intro r hr
    exact otherCutoff_eventuallyEq_zero_of_closedBall G hat hsep p r hr hx
  have hall : ∀ᶠ y in 𝓝 x, ∀ r : SphereLocalMinimum G, r ≠ p →
      sphereLocalMinimumCutoff G a t r y = 0 := by
    have hfin : ∀ r ∈ (Finset.univ : Finset (SphereLocalMinimum G)),
        ∀ᶠ y in 𝓝 x, r ≠ p → sphereLocalMinimumCutoff G a t r y = 0 := by
      intro r _hr
      by_cases hrp : r = p
      · exact Filter.Eventually.of_forall fun y hne ↦ (hne hrp).elim
      · exact (hzero r hrp).mono fun y hy _ ↦ hy
    exact (Finset.eventually_all Finset.univ).2 hfin |>.mono fun y hy r hrp ↦
      hy r (Finset.mem_univ r) hrp
  filter_upwards [hall] with y hy
  exact trigExteriorWeight_eq_cos_of_unique
    (sphereLocalMinimumCutoff G a t) y p hy

theorem exteriorWeight_hasScaledJetBoundAt
    {d D q : ℕ} {Bcut Bext a t : ℝ}
    (hcos : ∀ {f : (Fin (d + 1) → ℝ) → ℝ} {x},
      HasScaledJetBoundAt q t Bcut f x → f x ∈ Set.Icc 0 1 →
      HasScaledJetBoundAt q t Bext (fun y ↦ Real.cos ((Real.pi / 2) * f y)) x)
    (hBext : 0 ≤ Bext)
    (G : Form (d + 1) D) [Fintype (SphereLocalMinimum G)]
    (ha : 0 < a) (ht : 0 < t)
    (hsep : ∀ (p r : SphereLocalMinimum G), p ≠ r →
      2 * a * t < dist p.1 r.1)
    (hcut : ∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
      HasScaledJetBoundAt q t Bcut (sphereLocalMinimumCutoff G a t p) x)
    (x : Fin (d + 1) → ℝ) :
    HasScaledJetBoundAt q t (Bext + 1) (sphereExteriorWeight G a t) x := by
  classical
  have hat : 0 < a * t := mul_pos ha ht
  have hsmooth : ContDiff ℝ q (sphereExteriorWeight G a t) := by
    unfold sphereExteriorWeight
    exact trigExteriorWeight_contDiff q (sphereLocalMinimumCutoff G a t)
      (fun r ↦ by
        unfold sphereLocalMinimumCutoff
        exact scaledPatchCutoff_contDiff (Fin (d + 1) → ℝ) a t r.1 q)
  by_cases hnear : ∃ p : SphereLocalMinimum G, dist x p.1 ≤ a * t
  · obtain ⟨p, hp⟩ := hnear
    have hlocal := hcos (hcut p x)
      ⟨sphereLocalMinimumCutoff_nonneg G a t p x,
        sphereLocalMinimumCutoff_le_one G a t p x⟩
    have heq := sphereExteriorWeight_eventuallyEq_cos G hat hsep p hp
    refine ⟨hsmooth, ht, by linarith, ?_⟩
    intro j hj
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    exact (hlocal.2.2.2 j hj).trans (by linarith)
  · push_neg at hnear
    have hzero : ∀ p : SphereLocalMinimum G,
        sphereLocalMinimumCutoff G a t p =ᶠ[𝓝 x] 0 := by
      intro p
      exact sphereLocalMinimumCutoff_eventuallyEq_zero_of_dist_gt G hat p (hnear p)
    have hall : ∀ᶠ y in 𝓝 x, ∀ p : SphereLocalMinimum G,
        sphereLocalMinimumCutoff G a t p y = 0 := by
      have hfin : ∀ p ∈ (Finset.univ : Finset (SphereLocalMinimum G)),
          ∀ᶠ y in 𝓝 x, sphereLocalMinimumCutoff G a t p y = 0 := by
        intro p _hp
        exact hzero p
      exact (Finset.eventually_all Finset.univ).2 hfin |>.mono fun y hy p ↦
        hy p (Finset.mem_univ p)
    have hone : sphereExteriorWeight G a t =ᶠ[𝓝 x]
        (fun _ : Fin (d + 1) → ℝ ↦ (1 : ℝ)) := by
      filter_upwards [hall] with y hy
      exact trigExteriorWeight_eq_one_of_all_cutoff_eq_zero
        (sphereLocalMinimumCutoff G a t) y hy
    refine ⟨hsmooth, ht, by linarith, ?_⟩
    intro j hj
    rw [(hone.iteratedFDeriv ℝ j).self_of_nhds]
    have hc := hasScaledJetBoundAt_const (q := q) (x := x) ht
      (show 0 ≤ Bext + 1 by linarith)
      (show ‖(1 : ℝ)‖ ≤ Bext + 1 by simp; linarith)
    exact hc.2.2.2 j hj

/-- One pair of deterministic budgets controls all local sine weights and the exterior cosine
weight, independently of the number of minima. -/
theorem exists_patchWeight_jet_budgets (q : ℕ) {Bcut : ℝ} (hBcut : 0 ≤ Bcut) :
    ∃ Bpatch Bext : ℝ, 0 < Bpatch ∧ 0 < Bext ∧
      ∀ {d D : ℕ} (G : Form (d + 1) D) [Fintype (SphereLocalMinimum G)]
        {a t : ℝ}, 0 < a → 0 < t →
        (∀ (p r : SphereLocalMinimum G), p ≠ r →
          2 * a * t < dist p.1 r.1) →
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          HasScaledJetBoundAt q t Bcut (sphereLocalMinimumCutoff G a t p) x) →
        (∀ (p : SphereLocalMinimum G) (x : Fin (d + 1) → ℝ),
          HasScaledJetBoundAt q t Bpatch (spherePatchWeight G a t p) x) ∧
        (∀ x : Fin (d + 1) → ℝ,
          HasScaledJetBoundAt q t Bext (sphereExteriorWeight G a t) x) := by
  obtain ⟨Bpatch, hBpatch, hpatch⟩ := exists_trigPatchWeight_jet_budget q hBcut
  obtain ⟨Bcos, hBcos, hcos⟩ := exists_trigCosWeight_jet_budget q hBcut
  refine ⟨Bpatch, Bcos + 1, hBpatch, by linarith, ?_⟩
  intro d D G _ a t ha ht hsep hcut
  constructor
  · intro p x
    exact hpatch (hcut p x)
      ⟨sphereLocalMinimumCutoff_nonneg G a t p x,
        sphereLocalMinimumCutoff_le_one G a t p x⟩
  · intro x
    exact exteriorWeight_hasScaledJetBoundAt hcos hBcos.le G ha ht hsep hcut x

end OptimalConvergenceRates.AverageCase.UpperBounds
