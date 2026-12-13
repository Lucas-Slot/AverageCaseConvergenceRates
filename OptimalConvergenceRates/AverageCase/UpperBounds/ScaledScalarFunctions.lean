import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledJetCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Globally smooth safe reciprocal and square root

Schur elimination only evaluates reciprocal and square root on pivots in a fixed positive
spectral interval. A smooth positive floor makes both scalar operations globally smooth,
while agreeing exactly with the ordinary operations on that interval. Compactness and the
higher chain rule then preserve scale-`t` jet bounds at every finite order.
-/

open Set
open scoped Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- A globally positive smooth replacement for the identity below the threshold `2a`. -/
def positiveFloor (a x : ℝ) : ℝ :=
  a + Real.smoothTransition ((x - a) / a) * (x - a)

theorem positiveFloor_contDiff {a : ℝ} (q : ℕ) :
    ContDiff ℝ q (positiveFloor a) := by
  unfold positiveFloor
  fun_prop

theorem positiveFloor_ge {a x : ℝ} (ha : 0 < a) :
    a ≤ positiveFloor a x := by
  unfold positiveFloor
  by_cases hx : x ≤ a
  · have harg : (x - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) ha.le
    rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero]
  · have hxa : 0 ≤ x - a := sub_nonneg.mpr (le_of_not_ge hx)
    exact le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) hxa)

theorem positiveFloor_pos {a x : ℝ} (ha : 0 < a) :
    0 < positiveFloor a x :=
  ha.trans_le (positiveFloor_ge ha)

theorem positiveFloor_eq_self {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) :
    positiveFloor a x = x := by
  have hone : 1 ≤ (x - a) / a := by
    rw [le_div_iff₀ ha]
    linarith
  unfold positiveFloor
  rw [Real.smoothTransition.one_of_one_le hone]
  ring

/-- Globally smooth reciprocal agreeing with `x⁻¹` for `x ≥ 2a`. -/
def safeReciprocal (a x : ℝ) : ℝ :=
  (positiveFloor a x)⁻¹

theorem safeReciprocal_contDiff {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ContDiff ℝ q (safeReciprocal a) := by
  unfold safeReciprocal
  exact (positiveFloor_contDiff q).inv fun x ↦ (positiveFloor_pos ha).ne'

theorem safeReciprocal_eq_inv {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) :
    safeReciprocal a x = x⁻¹ := by
  rw [safeReciprocal, positiveFloor_eq_self ha hx]

/-- Globally smooth square root agreeing with `√x` for `x ≥ 2a`. -/
def safeSqrt (a x : ℝ) : ℝ :=
  Real.sqrt (positiveFloor a x)

theorem safeSqrt_contDiff {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ContDiff ℝ q (safeSqrt a) := by
  unfold safeSqrt
  exact (positiveFloor_contDiff q).sqrt fun x ↦ (positiveFloor_pos ha).ne'

theorem safeSqrt_eq_sqrt {a x : ℝ} (ha : 0 < a) (hx : 2 * a ≤ x) :
    safeSqrt a x = Real.sqrt x := by
  rw [safeSqrt, positiveFloor_eq_self ha hx]

/-- A finite family of derivative orders of a smooth scalar function has one common bound
on a compact interval. -/
theorem exists_uniform_scalar_jet_bound_on_Icc
    (q : ℕ) {h : ℝ → ℝ} (hh : ContDiff ℝ q h) (lo hi : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ q → ∀ x ∈ Icc lo hi,
      ‖iteratedFDeriv ℝ k h x‖ ≤ C := by
  classical
  have hexists (k : Fin (q + 1)) :
      ∃ C₀ : ℝ, ∀ x ∈ Icc lo hi,
        ‖iteratedFDeriv ℝ k h x‖ ≤ C₀ := by
    have hcontinuous : Continuous
        (fun x : ℝ ↦ ‖iteratedFDeriv ℝ k h x‖) :=
      continuous_norm.comp
        (hh.continuous_iteratedFDeriv (by exact_mod_cast (show (k : ℕ) ≤ q by omega)))
    obtain ⟨C₀, hC₀⟩ := bddAbove_def.mp
      (isCompact_Icc.bddAbove_image hcontinuous.continuousOn)
    exact ⟨C₀, fun x hx ↦ hC₀ _ ⟨x, hx, rfl⟩⟩
  let raw : Fin (q + 1) → ℝ := fun k ↦ Classical.choose (hexists k)
  let c : Fin (q + 1) → ℝ := fun k ↦ max (raw k) 0
  have hc_nonneg (k : Fin (q + 1)) : 0 ≤ c k := by
    exact le_max_right _ _
  have hc_bound (k : Fin (q + 1)) (x : ℝ) (hx : x ∈ Icc lo hi) :
      ‖iteratedFDeriv ℝ k h x‖ ≤ c k := by
    exact ((Classical.choose_spec (hexists k)) x hx).trans (le_max_left _ _)
  let C : ℝ := 1 + ∑ k : Fin (q + 1), c k
  have hsum_nonneg : 0 ≤ ∑ k : Fin (q + 1), c k :=
    Finset.sum_nonneg fun k _hk ↦ hc_nonneg k
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro k hk x hx
  let kk : Fin (q + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hlocal : ‖iteratedFDeriv ℝ k h x‖ ≤ c kk :=
    hc_bound kk x hx
  have hsum : c kk ≤ ∑ l : Fin (q + 1), c l :=
    Finset.single_le_sum (fun l _hl ↦ hc_nonneg l) (Finset.mem_univ kk)
  exact hlocal.trans (hsum.trans (by dsimp [C]; linarith))

/-- A positive scalar `B ≥ 1` is bounded by each of its positive powers. -/
theorem self_le_pow_of_one_le {B : ℝ} (hB : 1 ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    B ≤ B ^ k := by
  have hp := pow_le_pow_right₀ hB hk
  simpa using hp

/-- A scale-`t` jet bound implies an ordinary geometric derivative bound. -/
theorem HasScaledJetBoundAt.deriv_le_geometric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q k : ℕ} {t M : ℝ} {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x)
    (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ ((M + 1) / t) ^ k := by
  have ht := hf.2.1
  have hM := hf.2.2.1
  have hscaled := hf.2.2.2 k hkq
  have hraw : ‖iteratedFDeriv ℝ k f x‖ ≤ M / t ^ k := by
    rw [le_div_iff₀ (pow_pos ht k)]
    exact hscaled
  have hB : 1 ≤ M + 1 := by linarith
  have hMB0 : M ≤ M + 1 := by linarith
  have hMB : M ≤ (M + 1) ^ k :=
    hMB0.trans (self_le_pow_of_one_le hB hk1)
  calc
    ‖iteratedFDeriv ℝ k f x‖ ≤ M / t ^ k := hraw
    _ ≤ (M + 1) ^ k / t ^ k :=
      div_le_div_of_nonneg_right hMB (pow_nonneg ht.le k)
    _ = ((M + 1) / t) ^ k := by rw [div_pow]

/-- Composition with a globally smooth scalar function whose derivatives are uniformly
bounded on the relevant value interval preserves a scale-`t` jet budget. -/
theorem HasScaledJetBoundAt.comp_scalar_of_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M lo hi C : ℝ} {f : E → ℝ} {x : E}
    {h : ℝ → ℝ}
    (hf : HasScaledJetBoundAt q t M f x)
    (hh : ContDiff ℝ q h)
    (hfx : f x ∈ Icc lo hi)
    (hC : 0 ≤ C)
    (houter : ∀ k : ℕ, k ≤ q → ∀ y ∈ Icc lo hi,
      ‖iteratedFDeriv ℝ k h y‖ ≤ C) :
    HasScaledJetBoundAt q t
      ((Nat.factorial q : ℝ) * C * (M + 1) ^ q)
      (fun y ↦ h (f y)) x := by
  have ht := hf.2.1
  have hM := hf.2.2.1
  have hB : 1 ≤ M + 1 := by linarith
  refine ⟨hh.comp hf.1, ht,
    mul_nonneg (mul_nonneg (by positivity) hC) (pow_nonneg (by linarith) q), ?_⟩
  intro k hk
  have hcomp := norm_iteratedFDeriv_comp_le
    hh hf.1 (by exact_mod_cast hk) x
    (fun i hi ↦ houter i (hi.trans hk) (f x) hfx)
    (fun i hi1 hi ↦ hf.deriv_le_geometric hi1 (hi.trans hk))
  change ‖iteratedFDeriv ℝ k (h ∘ f) x‖ * t ^ k ≤ _
  calc
    ‖iteratedFDeriv ℝ k (h ∘ f) x‖ * t ^ k ≤
        ((Nat.factorial k : ℝ) * C * ((M + 1) / t) ^ k) * t ^ k := by
      gcongr
    _ = (Nat.factorial k : ℝ) * C * (M + 1) ^ k := by
      rw [div_pow]
      field_simp [ne_of_gt ht]
    _ ≤ (Nat.factorial q : ℝ) * C * (M + 1) ^ q := by
      gcongr

/-- Safe reciprocal preserves finite-order scale-aware jets. -/
theorem HasScaledJetBoundAt.safeReciprocal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M a hi : ℝ} {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x)
    (ha : 0 < a) (hfx : f x ∈ Icc (2 * a) hi) :
    ∃ C : ℝ, 0 < C ∧
      HasScaledJetBoundAt q t C (fun y ↦ safeReciprocal a (f y)) x := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_uniform_scalar_jet_bound_on_Icc q (safeReciprocal_contDiff ha q) (2 * a) hi
  have hMone : 0 < M + 1 := by linarith [hf.2.2.1]
  refine ⟨(Nat.factorial q : ℝ) * B * (M + 1) ^ q, ?_, ?_⟩
  · exact mul_pos (mul_pos (by positivity) hB) (pow_pos hMone q)
  · exact hf.comp_scalar_of_Icc (safeReciprocal_contDiff ha q) hfx hB.le hbound

/-- Safe square root preserves finite-order scale-aware jets. -/
theorem HasScaledJetBoundAt.safeSqrt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M a hi : ℝ} {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x)
    (ha : 0 < a) (hfx : f x ∈ Icc (2 * a) hi) :
    ∃ C : ℝ, 0 < C ∧
      HasScaledJetBoundAt q t C (fun y ↦ safeSqrt a (f y)) x := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_uniform_scalar_jet_bound_on_Icc q (safeSqrt_contDiff ha q) (2 * a) hi
  have hMone : 0 < M + 1 := by linarith [hf.2.2.1]
  refine ⟨(Nat.factorial q : ℝ) * B * (M + 1) ^ q, ?_, ?_⟩
  · exact mul_pos (mul_pos (by positivity) hB) (pow_pos hMone q)
  · exact hf.comp_scalar_of_Icc (safeSqrt_contDiff ha q) hfx hB.le hbound

end OptimalConvergenceRates.AverageCase.UpperBounds
