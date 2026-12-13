import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.PositiveQuartic

/-! The homogeneous Choi–Lam family with three soft directions and an arbitrary
number of normal directions. Coordinate zero is the pole. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers

def profileVars (h : ℕ) (r : ℝ) (i : Fin 4) : MvPolynomial (Fin (4+h)) ℝ :=
  if i = 0 then C r * X (i.castAdd h) else X (i.castAdd h)

def normalQuadratic (h : ℕ) : MvPolynomial (Fin (4+h)) ℝ :=
  ∑ j : Fin h, X (Fin.natAdd 4 j) ^ 2

def rescaledFamily (h d : ℕ) (c r : ℝ) : MvPolynomial (Fin (4+h)) ℝ :=
  sphereQuadratic (4+h) ^ (d-2) * eval₂ C (profileVars h r) (positiveQuartic c) +
    sphereQuadratic (4+h) ^ (d-1) * normalQuadratic h

theorem rescaledFamily_isHomogeneous (h : ℕ) {d : ℕ} (hd : 2 ≤ d) (c r : ℝ) :
    (rescaledFamily h d c r).IsHomogeneous (2*d) := by
  have hvar (i : Fin 4) : (profileVars h r i).IsHomogeneous 1 := by
    unfold profileVars
    split
    · exact isHomogeneous_C_mul_X _ _
    · exact isHomogeneous_X _ _
  have hprofile := (positiveQuartic_isHomogeneous c).eval₂ C (profileVars h r)
    (fun z ↦ isHomogeneous_C _ z) hvar
  have hnormal : (normalQuadratic h).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ (fun j _ ↦ isHomogeneous_X_pow _ _)
  have hquad := quadratic_isHomogeneous (4+h)
  exact (show 2*(d-2) + 1*4 = 2*d by omega) ▸
    (((hquad.pow (d-2)).mul hprofile).add (by
      convert (hquad.pow (d-1)).mul hnormal using 1 <;> omega))

/-- The soft and normal blocks are measured by their squared Euclidean norms. -/
def softSq {h : ℕ} (x : Fin (4+h) → ℝ) : ℝ :=
  ∑ i : Fin 3, x (i.succ.castAdd h) ^ 2

def normalSq {h : ℕ} (x : Fin (4+h) → ℝ) : ℝ :=
  ∑ j : Fin h, x (Fin.natAdd 4 j) ^ 2

def perturbationWeight {h : ℕ} (r : ℝ) (x : Fin (4+h) → ℝ) : ℝ :=
  r ^ 4 + softSq x ^ 2 + normalSq x

/-- Restriction to the four profile coordinates on the unit sphere. -/
theorem eval_rescaledFamily_sphere {h d : ℕ} (c r : ℝ) (x : Fin (4+h) → ℝ)
    (hx : x ∈ sphereSet (4+h)) : eval x (rescaledFamily h d c r) =
      eval (Fin.cons (r * x ((0 : Fin 4).castAdd h))
        (fun i : Fin 3 ↦ x (i.succ.castAdd h))) (positiveQuartic c) + normalSq x := by
  have hρ : eval x (sphereQuadratic (4+h)) = 1 := hx
  simp only [rescaledFamily, map_add, map_mul, map_pow, hρ, one_pow, one_mul, ← eval_assoc]
  congr 1
  · apply congrArg (fun y ↦ eval y (positiveQuartic c))
    funext i
    exact Fin.cases (by simp [profileVars]) (fun j ↦ by simp [profileVars]) i
  · simp [normalQuadratic, normalSq]

private theorem coercive_weight {T U V r c : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hs : T + U + V = 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 0 < c) :
    min c 1 / 3 * (r^4 + U^2 + V) ≤ c * (r^2*T+U)^2 + V := by
  let A := r^2*T+U
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hr2 : r^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') (by linarith : 0 ≤ 1+r)]
  have hs2 : r^2 ≤ A+V := by
    dsimp [A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (add_nonneg hU hV),
      congrArg (r^2 * ·) hs]
  have h1 := pow_le_pow_left₀ (sq_nonneg r) hs2 2
  have h2 : U^2 ≤ A^2 := pow_le_pow_left₀ hU (le_add_of_nonneg_left (by positivity)) 2
  have hV2 : V^2 ≤ V := by nlinarith [mul_nonneg hV (by linarith : 0 ≤ 1-V)]
  have hw : r ^ 4 + U ^ 2 + V ≤ 3 * (A ^ 2 + V) := by
    nlinarith [sq_nonneg (A-V)]
  have hm := mul_le_mul_of_nonneg_left hw (le_min hc.le (by norm_num : (0:ℝ) ≤ 1))
  have hmA := mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg A)
  have hmV := mul_le_mul_of_nonneg_right (min_le_right c 1) hV
  change _ ≤ c * A^2 + V
  nlinarith

theorem rescaledFamily_coercive (h d : ℕ) {c r : ℝ} (hc : 0 < c)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (x : Fin (4+h) → ℝ) (hx : x ∈ sphereSet (4+h)) :
    min c 1 / 3 * perturbationWeight r x ≤ eval x (rescaledFamily h d c r) := by
  have hρ : eval x (sphereQuadratic (4+h)) = 1 := hx
  have hx' : ∑ i, x i ^ 2 = 1 := by simpa [sphereQuadratic] using hρ
  have hv : eval x (normalQuadratic h) = normalSq x := by simp [normalQuadratic, normalSq]
  have hdec : x ((0 : Fin 4).castAdd h) ^ 2 + softSq x + normalSq x = 1 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_succ] at hx'
    exact hx'
  let y (i : Fin 4) := eval x (profileVars h r i)
  have hy : ∑ i, y i ^ 2 = r^2 * x ((0 : Fin 4).castAdd h)^2 + softSq x := by
    rw [Fin.sum_univ_succ]
    simp [y, profileVars, softSq, mul_pow]
  have he : eval x (eval₂ C (profileVars h r) (positiveQuartic c)) =
      eval y (positiveQuartic c) := by
    exact (eval_assoc _ _ _).symm
  rw [rescaledFamily, map_add, map_mul, map_mul, map_pow, map_pow, hρ, one_pow, one_pow,
    one_mul, one_mul, hv, he]
  have hp := positiveQuartic_coercive c y
  rw [hy] at hp
  exact (coercive_weight (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hdec hr hr' hc).trans (add_le_add_left hp _)

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
