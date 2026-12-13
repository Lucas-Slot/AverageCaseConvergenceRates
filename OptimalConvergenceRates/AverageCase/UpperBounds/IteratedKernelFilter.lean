import OptimalConvergenceRates.AverageCase.UpperBounds.FactorVector
import OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.ContinuousRootFilter

/-!
Algebraic identities for finite Boolean iteration of the continuous sphere kernel.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

/-- Boolean iteration written recursively so every positive kernel iterate retains the same
polynomial range degree. -/
def booleanIterate {A : Type} [AddCommGroup A] (K : A → A) : ℕ → A → A
  | 0, _ => 0
  | m + 1, f => booleanIterate K m f + K (f - booleanIterate K m f)

@[simp]
theorem booleanIterate_zero {A : Type} [AddCommGroup A] (K : A → A) (f : A) :
    booleanIterate K 0 f = 0 := rfl

@[simp]
theorem booleanIterate_succ {A : Type} [AddCommGroup A] (K : A → A) (m : ℕ) (f : A) :
    booleanIterate K (m + 1) f = booleanIterate K m f + K (f - booleanIterate K m f) := rfl

/-- The one-step residual operator `I - K`. -/
def kernelResidual {A : Type} [AddCommGroup A] (K : A → A) (f : A) : A := f - K f

@[simp]
theorem kernelResidual_apply {A : Type} [AddCommGroup A] (K : A → A) (f : A) :
    kernelResidual K f = f - K f := rfl

/-- The residual after the next Boolean step is obtained by applying `I - K` to the current
residual. -/
theorem booleanResidual_succ {A : Type} [AddCommGroup A] (K : A → A) (m : ℕ) (f : A) :
    f - booleanIterate K (m + 1) f = kernelResidual K (f - booleanIterate K m f) := by
  rw [booleanIterate_succ, kernelResidual]
  abel

/-- The order-`m` Boolean residual is exactly `(I - K)^[m]`. This is the identity that turns a
second-order one-step estimate into the `2m`-order estimate used downstream. -/
theorem booleanResidual_eq_iterate {A : Type} [AddCommGroup A]
    (K : A → A) (m : ℕ) (f : A) :
    f - booleanIterate K m f = (kernelResidual K)^[m] f := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [booleanResidual_succ, ih]
      simp only [Function.iterate_succ_apply']

/-- Equivalent closed form for the Boolean approximant. -/
theorem booleanIterate_eq_sub_iterate_residual {A : Type} [AddCommGroup A]
    (K : A → A) (m : ℕ) (f : A) :
    booleanIterate K m f = f - (kernelResidual K)^[m] f := by
  have h := booleanResidual_eq_iterate K m f
  rw [← h]
  abel

/-- Additivity of every finite Boolean iterate follows from additivity of the kernel. -/
theorem booleanIterate_add {A : Type} [AddCommGroup A] (K : A →+ A)
    (m : ℕ) (f g : A) :
    booleanIterate K m (f + g) = booleanIterate K m f + booleanIterate K m g := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [booleanIterate_succ, ih]
      rw [show f + g - (booleanIterate K m f + booleanIterate K m g) =
        (f - booleanIterate K m f) + (g - booleanIterate K m g) by abel, map_add]
      abel

/-- Compatibility of every finite Boolean iterate with scalar multiplication. -/
theorem booleanIterate_smul {R A : Type} [Semiring R] [AddCommGroup A] [Module R A]
    (K : A →ₗ[R] A) (m : ℕ) (c : R) (f : A) :
    booleanIterate K m (c • f) = c • booleanIterate K m f := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [booleanIterate_succ, ih]
      rw [← smul_sub, map_smul, smul_add]

/-- A positive Boolean iterate stays in any additive subgroup containing the range of `K`.
Consequently, if every kernel output has one fixed polynomial degree bound, iteration does not
multiply that degree bound by the number of steps. -/
theorem booleanIterate_mem_of_range_subset {A : Type} [AddCommGroup A]
    (K : A → A) (S : AddSubgroup A) (hK : ∀ f, K f ∈ S)
    {m : ℕ} (hm : 0 < m) (f : A) : booleanIterate K m f ∈ S := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [booleanIterate_succ]
      apply S.add_mem _ (hK _)
      by_cases hmzero : m = 0
      · simp [hmzero]
      · exact ih (Nat.pos_of_ne_zero hmzero)

/-- Contract required of the order-`m` scalar Boolean filter. The polynomial-range and linearity
parts are explicit here; `booleanResidual_eq_iterate` supplies the algebraic order-`m` residual
identity used together with the analytic one-step kernel estimate. -/
def HasIteratedKernelFilter (n _m : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, 0 < k →
    ∃ T : ((Fin n → ℝ) → ℝ) → MvPolynomial (Fin n) ℝ,
      (∀ f, (T f).totalDegree ≤ b * k) ∧
      (∀ f g c, T (fun x ↦ f x + c * g x) = T f + MvPolynomial.C c * T g)

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
