import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedFifthMinor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardTangentAtOrigin
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! The real stationary tangent and bend in a fixed, unscaled frame.
Their defining rows involve only derivatives with at least one hard slot. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def realHardRow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ((E × (Fin n → ℝ)) →L[ℝ] ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℝ ((0,Pi.single i 1) : E × (Fin n → ℝ))

theorem realHardRow_eq_zero (L : (E × (Fin n → ℝ)) →L[ℝ] ℝ) (h : realHardRow E n L=0) (z : Fin n → ℝ) :
    L (0,z)=0 := by
  let A := L.comp (ContinuousLinearMap.inr ℝ E (Fin n → ℝ))
  have he : z=∑ i, z i • Pi.single i (1:ℝ) := by ext1 j; simp [Finset.sum_apply,Pi.single_apply]
  have hs (i : Fin n) : A (Pi.single i 1)=0 := congrFun h i
  change A z=0
  rw [he,map_sum]
  simp only [map_smul,hs,smul_zero,sum_const_zero]

def realHardMatrix (g : E × (Fin n → ℝ) → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ((realHardRow E n).comp (fderiv ℝ (fderiv ℝ g) 0)).comp (ContinuousLinearMap.inr ℝ E _)

theorem realHardMatrix_invertible {g : E × (Fin n → ℝ) → ℝ}
    (hpos : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) :
    (realHardMatrix g).IsInvertible := by
  let A := realHardMatrix g
  have hi : Function.Injective A := by
    intro x y he
    by_contra hn
    have hz : A (x-y)=0 := by rw [map_sub,he,sub_self]
    have h := realHardRow_eq_zero _ hz (x-y)
    exact (hpos _ (sub_ne_zero.mpr hn)).ne' h
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

def realHardTangent (g : E × (Fin n → ℝ) → ℝ) (u : E) : E × (Fin n → ℝ) :=
  (u,-(realHardMatrix g).inverse (realHardRow E n (fderiv ℝ (fderiv ℝ g) 0 (u,0))))

def realHardBend (g : E × (Fin n → ℝ) → ℝ) (v : E × (Fin n → ℝ)) : E × (Fin n → ℝ) :=
  (0,(-1/2:ℝ) • (realHardMatrix g).inverse (realHardRow E n (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 v v)))

theorem real_hard_parabola_rows {g : E × (Fin n → ℝ) → ℝ} (hi : (realHardMatrix g).IsInvertible) (u : E) :
    let l := realHardTangent g u
    let w := realHardBend g l
    ∀ z : Fin n → ℝ, fderiv ℝ (fderiv ℝ g) 0 l (0,z)=0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 l l (0,z)+2*fderiv ℝ (fderiv ℝ g) 0 w (0,z)=0 := by
  intro l w z
  let G := realHardRow E n
  let H := fderiv ℝ (fderiv ℝ g) 0
  let C := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0
  let A := realHardMatrix g
  have he (v : Fin n → ℝ) : A (A.inverse v)=v := (hi.inverse_apply_eq.mp rfl).symm
  have hl : l=(u,0)+(0,-A.inverse (G (H (u,0)))) := by simp [l,realHardTangent,A,G,H]
  constructor
  · apply realHardRow_eq_zero
    rw [hl,map_add,map_add]
    change G (H (u,0))+A (-A.inverse (G (H (u,0))))=0
    rw [map_neg,he,add_neg_cancel]
  · change (C l l+(2:ℝ) • H w) (0,z)=0
    apply realHardRow_eq_zero
    rw [map_add,map_smul]
    change G (C l l)+(2:ℝ) • A ((-1/2:ℝ) • A.inverse (G (C l l)))=0
    rw [map_smul,he,smul_smul]
    norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
