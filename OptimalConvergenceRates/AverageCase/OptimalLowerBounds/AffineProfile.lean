import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.PositiveQuartic
import Mathlib.Algebra.MvPolynomial.Funext

/-! Dehomogenization at the pole preserves the quadratic SOS obstruction. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

/-- Homogenize every affine term to the prescribed degree in the new first variable. -/
def homogeneousLift {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n+1)) ℝ :=
  ∑ e ∈ p.support, C (p.coeff e) *
    (X 0 ^ (d - e.degree) * ∏ i : Fin n, X i.succ ^ e i)

theorem homogeneousLift_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) : (homogeneousLift d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro e he
  have hd : e.degree ≤ d := (le_totalDegree he).trans hp
  have hprod := IsHomogeneous.prod univ (fun i : Fin n ↦ (X i.succ : MvPolynomial _ ℝ) ^ e i)
    (fun i ↦ e i) (fun i _ ↦ isHomogeneous_X_pow _ _)
  rw [← Finsupp.degree_eq_sum] at hprod
  have ht := ((isHomogeneous_X_pow (0 : Fin (n+1)) (d-e.degree)).mul hprod).C_mul (p.coeff e)
  simpa only [Nat.sub_add_cancel hd] using ht

theorem eval_homogeneousLift {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval (Fin.cons 1 x) (homogeneousLift d p) = eval x p := by
  rw [eval_eq' x p]
  simp [homogeneousLift]

/-- Equality on the affine chart determines a homogeneous polynomial of the given degree. -/
theorem eq_of_chart_eval {n d : ℕ} {p q : MvPolynomial (Fin (n+1)) ℝ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (h : ∀ x : Fin n → ℝ, eval (Fin.cons 1 x) p = eval (Fin.cons 1 x) q) : p = q := by
  apply MvPolynomial.funext_set (fun _ ↦ Set.Ioi (0 : ℝ)) (fun _ ↦ Set.Ioi_infinite _)
  intro x hx
  have hx0 : x 0 ≠ 0 := (show 0 < x 0 from hx 0 (Set.mem_univ _)).ne'
  let y (i : Fin n) := x i.succ / x 0
  have he : x = fun i ↦ x 0 * Fin.cons (α := fun _ ↦ ℝ) 1 y i := by
    funext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    change x j.succ = x 0 * (x j.succ / x 0)
    field_simp
  calc
    eval x p = x 0 ^ d * eval (Fin.cons 1 y) p := by
      rw [← Kostlan.eval_scaled_argument hp, ← he]
    _ = x 0 ^ d * eval (Fin.cons 1 y) q := by rw [h]
    _ = eval x q := by
      rw [← Kostlan.eval_scaled_argument hq, ← he]

def affineProfile (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  eval₂ C (Fin.cons 1 X) (positiveQuartic c)

theorem eval_affineProfile (c : ℝ) (x : Fin 3 → ℝ) :
    eval x (affineProfile c) = eval (Fin.cons 1 x) (positiveQuartic c) := by
  rw [affineProfile, ← eval_assoc]
  apply congrArg (fun v : Fin 4 → ℝ ↦ eval v (positiveQuartic c))
  funext i
  exact Fin.cases (by simp) (fun j ↦ by simp) i

/-- A quadratic SOS for the affine profile would give a quadratic SOS for the original form. -/
theorem lift_affineProfile_sos {c : ℝ} (s : DegreeBoundedSOS (affineProfile c) 2) :
    Nonempty (DegreeBoundedSOS (positiveQuartic c) 2) := by
  let q (i : Fin s.N) := homogeneousLift 2 (s.P i)
  have hq (i) : (q i).IsHomogeneous 2 := homogeneousLift_isHomogeneous (s.degree i)
  refine ⟨⟨s.N, q, ?_, fun i ↦ (hq i).totalDegree_le⟩⟩
  apply eq_of_chart_eval (positiveQuartic_isHomogeneous c)
    (IsHomogeneous.sum _ _ _ (fun i _ ↦ (hq i).pow 2))
  intro x
  rw [← eval_affineProfile]
  calc
    eval x (affineProfile c) = eval x (∑ i, s.P i ^ 2) := congrArg (eval x) s.decomp
    _ = _ := by simp [q, eval_homogeneousLift]

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
