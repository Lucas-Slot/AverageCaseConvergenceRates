import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledScalarFunctions
import OptimalConvergenceRates.AverageCase.UpperBounds.ScaledJetAlgebra

/-!
# Canonical scalar jet budgets

The safe reciprocal and square-root constants are chosen once from their compact spectral
intervals. The resulting budgets depend only on the derivative order, interval, and incoming
jet budget, so they can be iterated through a finite Schur elimination.
-/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

/-- A version parameterized by an explicitly positive floor. -/
def safeReciprocalOuterJetBoundOfPos (q : ℕ) (a hi : ℝ) (ha : 0 < a) : ℝ :=
  Classical.choose
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeReciprocal_contDiff ha q) (2 * a) hi)

theorem safeReciprocalOuterJetBoundOfPos_pos
    (q : ℕ) {a : ℝ} (hi : ℝ) (ha : 0 < a) :
    0 < safeReciprocalOuterJetBoundOfPos q a hi ha :=
  (Classical.choose_spec
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeReciprocal_contDiff ha q) (2 * a) hi)).1

theorem safeReciprocalOuterJetBoundOfPos_bound
    (q : ℕ) {a : ℝ} (hi : ℝ) (ha : 0 < a)
    (k : ℕ) (hk : k ≤ q) (x : ℝ) (hx : x ∈ Set.Icc (2 * a) hi) :
    ‖iteratedFDeriv ℝ k (safeReciprocal a) x‖ ≤
      safeReciprocalOuterJetBoundOfPos q a hi ha :=
  (Classical.choose_spec
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeReciprocal_contDiff ha q) (2 * a) hi)).2 k hk x hx

/-- One fixed common derivative bound for the safe square root on its spectral interval. -/
def safeSqrtOuterJetBoundOfPos (q : ℕ) (a hi : ℝ) (ha : 0 < a) : ℝ :=
  Classical.choose
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeSqrt_contDiff ha q) (2 * a) hi)

theorem safeSqrtOuterJetBoundOfPos_pos
    (q : ℕ) {a : ℝ} (hi : ℝ) (ha : 0 < a) :
    0 < safeSqrtOuterJetBoundOfPos q a hi ha :=
  (Classical.choose_spec
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeSqrt_contDiff ha q) (2 * a) hi)).1

theorem safeSqrtOuterJetBoundOfPos_bound
    (q : ℕ) {a : ℝ} (hi : ℝ) (ha : 0 < a)
    (k : ℕ) (hk : k ≤ q) (x : ℝ) (hx : x ∈ Set.Icc (2 * a) hi) :
    ‖iteratedFDeriv ℝ k (safeSqrt a) x‖ ≤
      safeSqrtOuterJetBoundOfPos q a hi ha :=
  (Classical.choose_spec
    (exists_uniform_scalar_jet_bound_on_Icc q
      (safeSqrt_contDiff ha q) (2 * a) hi)).2 k hk x hx

/-- The deterministic outgoing reciprocal budget. -/
def safeReciprocalJetBudget (q : ℕ) (a hi M : ℝ) (ha : 0 < a) : ℝ :=
  (Nat.factorial q : ℝ) *
    safeReciprocalOuterJetBoundOfPos q a hi ha * (M + 1) ^ q

theorem safeReciprocalJetBudget_pos
    (q : ℕ) {a hi M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    0 < safeReciprocalJetBudget q a hi M ha := by
  unfold safeReciprocalJetBudget
  exact mul_pos
    (mul_pos (by positivity) (safeReciprocalOuterJetBoundOfPos_pos q hi ha))
    (pow_pos (by linarith) q)

theorem HasScaledJetBoundAt.safeReciprocal_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M a hi : ℝ} {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x)
    (ha : 0 < a) (hfx : f x ∈ Set.Icc (2 * a) hi) :
    HasScaledJetBoundAt q t (safeReciprocalJetBudget q a hi M ha)
      (fun y ↦ OptimalConvergenceRates.AverageCase.UpperBounds.safeReciprocal a (f y)) x := by
  unfold safeReciprocalJetBudget
  exact hf.comp_scalar_of_Icc (safeReciprocal_contDiff ha q) hfx
    (safeReciprocalOuterJetBoundOfPos_pos q hi ha).le
    (safeReciprocalOuterJetBoundOfPos_bound q hi ha)

/-- The deterministic outgoing square-root budget. -/
def safeSqrtJetBudget (q : ℕ) (a hi M : ℝ) (ha : 0 < a) : ℝ :=
  (Nat.factorial q : ℝ) *
    safeSqrtOuterJetBoundOfPos q a hi ha * (M + 1) ^ q

theorem safeSqrtJetBudget_pos
    (q : ℕ) {a hi M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    0 < safeSqrtJetBudget q a hi M ha := by
  unfold safeSqrtJetBudget
  exact mul_pos
    (mul_pos (by positivity) (safeSqrtOuterJetBoundOfPos_pos q hi ha))
    (pow_pos (by linarith) q)

theorem HasScaledJetBoundAt.safeSqrt_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℕ} {t M a hi : ℝ} {f : E → ℝ} {x : E}
    (hf : HasScaledJetBoundAt q t M f x)
    (ha : 0 < a) (hfx : f x ∈ Set.Icc (2 * a) hi) :
    HasScaledJetBoundAt q t (safeSqrtJetBudget q a hi M ha)
      (fun y ↦ OptimalConvergenceRates.AverageCase.UpperBounds.safeSqrt a (f y)) x := by
  unfold safeSqrtJetBudget
  exact hf.comp_scalar_of_Icc (safeSqrt_contDiff ha q) hfx
    (safeSqrtOuterJetBoundOfPos_pos q hi ha).le
    (safeSqrtOuterJetBoundOfPos_bound q hi ha)

end OptimalConvergenceRates.AverageCase.UpperBounds
