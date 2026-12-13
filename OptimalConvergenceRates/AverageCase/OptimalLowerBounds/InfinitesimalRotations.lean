import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.MovingFamily

/-! Infinitesimal rotations of the unscaled Choi–Lam family. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers QuarticConvergence

abbrev poleVar (h : ℕ) : MvPolynomial (Fin (4+h)) ℝ := X (poleIndex h)
abbrev softVar {h : ℕ} (i : Fin 3) : MvPolynomial (Fin (4+h)) ℝ := X (softIndex h i)
abbrev normalVar {h : ℕ} (j : Fin h) : MvPolynomial (Fin (4+h)) ℝ := X (normalIndex h j)

@[simp] theorem softIndex_inj {h : ℕ} {i j : Fin 3} : softIndex h i = softIndex h j ↔ i = j := by
  simp [softIndex]
@[simp] theorem normalIndex_inj {h : ℕ} {i j : Fin h} : normalIndex h i = normalIndex h j ↔ i = j := by
  simp [normalIndex]
@[simp] theorem soft_ne_pole (h : ℕ) (i : Fin 3) : softIndex h i ≠ poleIndex h := by
  intro he
  have H := congrArg Fin.val he
  change i.val+1 = 0 at H
  omega
@[simp] theorem pole_ne_soft (h : ℕ) (i : Fin 3) : poleIndex h ≠ softIndex h i := Ne.symm (soft_ne_pole h i)
@[simp] theorem soft_ne_normal (h : ℕ) (i : Fin 3) (j : Fin h) : softIndex h i ≠ normalIndex h j := by
  intro he
  have H := congrArg Fin.val he
  change i.val+1 = 4+j.val at H
  omega
@[simp] theorem normal_ne_soft (h : ℕ) (i : Fin 3) (j : Fin h) : normalIndex h j ≠ softIndex h i :=
  Ne.symm (soft_ne_normal h i j)
@[simp] theorem pole_ne_normal (h : ℕ) (j : Fin h) : poleIndex h ≠ normalIndex h j := by
  intro he
  have H := congrArg Fin.val he
  change 0 = 4+j.val at H
  omega
@[simp] theorem normal_ne_pole (h : ℕ) (j : Fin h) : normalIndex h j ≠ poleIndex h :=
  Ne.symm (pole_ne_normal h j)

def softQuartic (h : ℕ) (c : ℝ) : MvPolynomial (Fin (4+h)) ℝ :=
  softVar 0^2 * softVar 1^2 + softVar 1^2 * softVar 2^2 + softVar 2^2 * softVar 0^2 +
    C c * (∑ i : Fin 3, softVar i^2)^2

theorem rescaledFamily_zero (h d : ℕ) (c : ℝ) :
    rescaledFamily h d c 0 = sphereQuadratic (4+h)^(d-2) * softQuartic h c +
      sphereQuadratic (4+h)^(d-1) * normalQuadratic h := by
  have he : eval₂ C (profileVars h 0) (positiveQuartic c) = softQuartic h c := by
    change aeval (profileVars h 0) (positiveQuartic c) = _
    simp [positiveQuartic, choiLamQuartic, profileVars, sphereQuadratic, Fin.sum_univ_succ,
      softQuartic, softVar, softIndex]
    <;> ring
  rw [rescaledFamily, he]

def softSlope (c : ℝ) (i j : Fin 3) : ℝ := if i=j then 4*c else 2+4*c

theorem pderiv_softQuartic_soft (h : ℕ) (c : ℝ) (i : Fin 3) :
    pderiv (softIndex h i) (softQuartic h c) =
      ∑ j : Fin 3, C (softSlope c i j) * softVar i * softVar j^2 := by
  have h2 : (C 2 : MvPolynomial (Fin (4+h)) ℝ) = 2 := map_ofNat _ _
  have h4 : (C 4 : MvPolynomial (Fin (4+h)) ℝ) = 4 := map_ofNat _ _
  fin_cases i <;>
    simp [softQuartic, softSlope, Fin.sum_univ_three, pderiv_pow, pderiv_mul, pderiv_C,
      softVar, Pi.single_apply, map_add, map_mul, h2, h4] <;> ring

theorem pderiv_softQuartic_pole (h : ℕ) (c : ℝ) :
    pderiv (poleIndex h) (softQuartic h c) = 0 := by
  simp [softQuartic, pderiv_pow, pderiv_mul, pderiv_C, softVar, Pi.single_apply]

theorem pderiv_softQuartic_normal (h : ℕ) (c : ℝ) (j : Fin h) :
    pderiv (normalIndex h j) (softQuartic h c) = 0 := by
  simp [softQuartic, pderiv_pow, pderiv_mul, pderiv_C, softVar, Pi.single_apply]

private theorem normalQuadratic_sum (h : ℕ) : normalQuadratic h = ∑ j : Fin h, (X (normalIndex h j))^2 := rfl

theorem pderiv_normalQuadratic_pole (h : ℕ) :
    pderiv (poleIndex h) (normalQuadratic h) = 0 := by
  simp [normalQuadratic_sum, pderiv_pow, Pi.single_apply]

theorem pderiv_normalQuadratic_soft (h : ℕ) (i : Fin 3) :
    pderiv (softIndex h i) (normalQuadratic h) = 0 := by
  simp [normalQuadratic_sum, pderiv_pow, Pi.single_apply]

theorem pderiv_normalQuadratic_normal (h : ℕ) (j : Fin h) :
    pderiv (normalIndex h j) (normalQuadratic h) = 2 * normalVar j := by
  simp [normalQuadratic_sum, pderiv_pow, Pi.single_apply, normalVar]

private theorem generator_radial_mul {n : ℕ} (i j : Fin n) (d : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    rotationGenerator i j (sphereQuadratic n^d * P) = sphereQuadratic n^d * rotationGenerator i j P := by
  simp only [rotationGenerator, pderiv_mul, pderiv_pow, pderiv_sphereQuadratic]
  ring

def Motion.column {h : ℕ} (d : ℕ) (c : ℝ) (m : Motion h) : MvPolynomial (Fin (4+h)) ℝ :=
  match m with
  | .constant => sphereQuadratic (4+h)^d
  | .poleNormal j => rotationGenerator (poleIndex h) (normalIndex h j) (rescaledFamily h d c 0)
  | .softNormal i j => rotationGenerator (softIndex h i) (normalIndex h j) (rescaledFamily h d c 0)
  | .poleSoft i => rotationGenerator (poleIndex h) (softIndex h i) (rescaledFamily h d c 0)

private theorem generator_family {h : ℕ} (d : ℕ) (c : ℝ) (i j : Fin (4+h)) :
    rotationGenerator i j (rescaledFamily h d c 0) =
      sphereQuadratic (4+h)^(d-2)*rotationGenerator i j (softQuartic h c) +
      sphereQuadratic (4+h)^(d-1)*rotationGenerator i j (normalQuadratic h) := by
  rw [rescaledFamily_zero, ← generator_radial_mul, ← generator_radial_mul]
  simp only [rotationGenerator, map_add]
  ring

theorem column_poleNormal {h : ℕ} (d : ℕ) (c : ℝ) (j : Fin h) :
    (Motion.poleNormal j).column d c =
      2 * (sphereQuadratic (4+h)^(d-1) * (poleVar h * normalVar j)) := by
  rw [Motion.column, generator_family]
  simp [rotationGenerator, pderiv_softQuartic_normal, pderiv_softQuartic_pole,
    pderiv_normalQuadratic_normal, pderiv_normalQuadratic_pole, poleVar, normalVar]
  <;> ring

theorem column_poleSoft {h : ℕ} (d : ℕ) (c : ℝ) (i : Fin 3) :
    (Motion.poleSoft (h := h) i).column d c =
      ∑ k : Fin 3, C (softSlope c i k) * (sphereQuadratic (4+h)^(d-2) *
        (poleVar h * softVar i * softVar k^2)) := by
  rw [Motion.column, generator_family]
  simp only [rotationGenerator, pderiv_softQuartic_soft, pderiv_softQuartic_pole,
    pderiv_normalQuadratic_soft, pderiv_normalQuadratic_pole, mul_zero, sub_zero, add_zero,
    Finset.mul_sum, poleVar, softVar]
  apply sum_congr rfl
  intro k _
  ring

theorem column_softNormal {h : ℕ} (d : ℕ) (c : ℝ) (i : Fin 3) (j : Fin h) :
    (Motion.softNormal i j).column d c =
      2 * (sphereQuadratic (4+h)^(d-1) * (softVar i * normalVar j)) -
      ∑ k : Fin 3, C (softSlope c i k) * (sphereQuadratic (4+h)^(d-2) *
        (normalVar j * softVar i * softVar k^2)) := by
  rw [Motion.column, generator_family]
  simp only [rotationGenerator, pderiv_softQuartic_normal, pderiv_softQuartic_soft,
    pderiv_normalQuadratic_normal, pderiv_normalQuadratic_soft, mul_zero, sub_zero, zero_sub,
    mul_neg, Finset.mul_sum, normalVar, softVar]
  have he : ∑ k : Fin 3, sphereQuadratic (4+h)^(d-2) *
      (X (normalIndex h j) * (C (softSlope c i k) * X (softIndex h i) * X (softIndex h k)^2)) =
      ∑ k : Fin 3, C (softSlope c i k) * (sphereQuadratic (4+h)^(d-2) *
        (X (normalIndex h j) * X (softIndex h i) * X (softIndex h k)^2)) := by
    apply sum_congr rfl
    intro k _
    ring
  rw [he]
  ring

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
