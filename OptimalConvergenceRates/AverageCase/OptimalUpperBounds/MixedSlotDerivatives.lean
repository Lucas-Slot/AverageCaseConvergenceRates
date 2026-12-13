import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealHardParabola

/-! On a slice of the Gaussian jet, arbitrary pure soft coefficients disappear
from the hard derivative. Only the free mixed cubic changes the bend equation. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {n : ℕ}

def mixedSlotPerturbation (g : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ) (φ : (Fin 2 → ℝ) → ℝ)
    (i : Fin 2) (j : Fin n) (a b : ℝ) (x : (Fin 2 → ℝ) × (Fin n → ℝ)) :=
  g x+φ x.1+(a*(x.1 i)^2+b*(x.1 i)^3)*x.2 j

theorem mixedSlotPerturbation_contDiff {g : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hφ : ContDiff ℝ ⊤ φ) (i : Fin 2) (j : Fin n) (a b : ℝ) :
    ContDiff ℝ ⊤ (mixedSlotPerturbation g φ i j a b) := by
  unfold mixedSlotPerturbation
  fun_prop

theorem mixed_slot_gradient {g : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hφ : ContDiff ℝ ⊤ φ) (i : Fin 2) (j : Fin n) (a b : ℝ)
    (x : (Fin 2 → ℝ) × (Fin n → ℝ)) (z : Fin n → ℝ) :
    fderiv ℝ (mixedSlotPerturbation g φ i j a b) x (0,z)=
      fderiv ℝ g x (0,z)+(a*(x.1 i)^2+b*(x.1 i)^3)*z j := by
  let G := mixedSlotPerturbation g φ i j a b
  let L (t : ℝ) := x+t • ((0 : Fin 2 → ℝ),z)
  have hL : HasDerivAt L (0,z) 0 := by
    simpa only [L,one_smul,zero_add,Pi.add_def] using (hasDerivAt_const (0:ℝ) x).add
      ((hasDerivAt_id' 0).smul_const ((0 : Fin 2 → ℝ),z))
  have hL₀ : L 0=x := by simp [L]
  have hG := (mixedSlotPerturbation_contDiff hg hφ i j a b).differentiable (by simp)
  have h₁ := ((hG (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL)
  have h₂ := ((hg.differentiable (by simp) (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL).add_const (φ x.1)
  have h₃ := (((hasDerivAt_id' (0:ℝ)).mul_const (z j)).const_add (x.2 j)).const_mul (a*(x.1 i)^2+b*(x.1 i)^3)
  have he : G ∘ L=fun t ↦ (g (L t)+φ x.1)+(a*(x.1 i)^2+b*(x.1 i)^3)*(x.2 j+t*z j) := by
    funext t
    simp [G,mixedSlotPerturbation,L,smul_eq_mul]
  change HasDerivAt (G ∘ L) _ 0 at h₁
  rw [he] at h₁
  have hh := h₁.unique (h₂.add h₃)
  simpa only [hL₀,one_mul] using hh

private theorem gradient_line_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ ⊤ g) (v z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (s • v) z) (fderiv ℝ (fderiv ℝ g) (t • v) v z) t := by
  have h := (hg.fderiv_right (m := ⊤) (by simp)).differentiable (by simp) (t • v)
  exact (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t
    (h.hasFDerivAt.comp_hasDerivAt t (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const v))

private theorem hessian_line_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (hg : ContDiff ℝ ⊤ g) (v z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ g) (s • v) v z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (t • v) v v z) t := by
  have h := ((hg.fderiv_right (m := ⊤) (by simp)).fderiv_right (m := ⊤) (by simp)).differentiable (by simp) (t • v)
  exact (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) v).hasFDerivAt.comp_hasDerivAt t
      (h.hasFDerivAt.comp_hasDerivAt t (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const v)))

theorem mixed_slot_hard_rows {g : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hφ : ContDiff ℝ ⊤ φ) (i : Fin 2) (j : Fin n) (a b : ℝ)
    (v : (Fin 2 → ℝ) × (Fin n → ℝ)) (z : Fin n → ℝ) :
    let G := mixedSlotPerturbation g φ i j a b
    fderiv ℝ (fderiv ℝ G) 0 v (0,z)=fderiv ℝ (fderiv ℝ g) 0 v (0,z) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ G)) 0 v v (0,z)=
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) 0 v v (0,z)+2*a*(v.1 i)^2*z j := by
  intro G
  let A := a*(v.1 i)^2*z j
  let B := b*(v.1 i)^3*z j
  have hG := mixedSlotPerturbation_contDiff hg hφ i j a b
  have he : (fun t : ℝ ↦ fderiv ℝ G (t • v) (0,z))=
      fun t ↦ fderiv ℝ g (t • v) (0,z)+A*t^2+B*t^3 := by
    funext t
    rw [show fderiv ℝ G (t • v) (0,z)=_ from mixed_slot_gradient hg hφ i j a b _ z]
    dsimp [A,B,smul_eq_mul]
    ring
  have hH (t : ℝ) : fderiv ℝ (fderiv ℝ G) (t • v) v (0,z)=
      fderiv ℝ (fderiv ℝ g) (t • v) v (0,z)+2*A*t+3*B*t^2 := by
    have h₁ := gradient_line_derivative hG v (0,z) t
    change HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (t • v) (0,z)) _ t at h₁
    rw [he] at h₁
    have h₂ := ((gradient_line_derivative hg v (0,z) t).add (((hasDerivAt_id' t).pow 2).const_mul A)).add
      (((hasDerivAt_id' t).pow 3).const_mul B)
    exact (h₁.unique h₂).trans (by ring)
  refine ⟨by simpa using hH 0,?_⟩
  have h₁ := hessian_line_derivative hG v (0,z) 0
  change HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ G) (t • v) v (0,z)) _ 0 at h₁
  rw [funext hH] at h₁
  have h₂ := ((hessian_line_derivative hg v (0,z) 0).add ((hasDerivAt_id' 0).const_mul (2*A))).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (3*B))
  have hh := h₁.unique h₂
  simp only [zero_smul] at hh
  exact hh.trans (by dsimp only [A]; ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
