import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticAtZero
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LineMatrixSOS
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GramCompression
import OptimalConvergenceRates.AverageCase.Kostlan.FormGeometry
import Mathlib.Algebra.MvPolynomial.Funext

/-! Quadratic squares for a nonnegative ternary quartic vanishing at a pole. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def binaryLift (d : ℕ) (u : Polynomial ℝ) : MvPolynomial (Fin 3) ℝ :=
  rename (fun i : Fin 2 ↦ i.castSucc) (u.homogenize d)

private theorem homogeneous_binaryLift (d : ℕ) (u : Polynomial ℝ) : (binaryLift d u).IsHomogeneous d :=
  u.isHomogeneous_homogenize.rename_isHomogeneous

private theorem eval_binaryLift {d : ℕ} (u : Polynomial ℝ) (hu : u.natDegree ≤ d) (x z : ℝ) :
    eval ![x,1,z] (binaryLift d u) = u.eval x := by
  rw [binaryLift, eval_rename]
  have he : ![x,1,z] ∘ (fun i : Fin 2 ↦ i.castSucc) = ![x,1] := by funext i; fin_cases i <;> rfl
  rw [he, Polynomial.eval_homogenize hu _ (by simp)]
  simp

private theorem ternary_ext_chart {d : ℕ} {p q : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (h : ∀ x z : ℝ, eval ![x,1,z] p = eval ![x,1,z] q) : p = q := by
  let S := {v : Fin 3 → ℝ | v 1 ≠ 0}
  have hd : Dense S := (dense_compl_singleton (0:ℝ)).preimage (isOpenMap_eval (1:Fin 3))
  have hs : Set.EqOn (fun v ↦ eval v p) (fun v ↦ eval v q) S := by
    intro v hv
    have hv₁ : v 1 ≠ 0 := hv
    let u : Fin 3 → ℝ := ![v 0/v 1,1,v 2/v 1]
    have he : v = fun j ↦ v 1*u j := by
      funext j
      fin_cases j <;> simp [u] <;> field_simp
    calc eval v p = eval (fun j ↦ v 1*u j) p := congrArg (fun w ↦ eval w p) he
         _ = (v 1)^d * eval u p := Kostlan.eval_scaled_argument hp .. 
         _ = (v 1)^d * eval u q := congrArg ((v 1)^d * ·) (h ..)
         _ = _ := (Kostlan.eval_scaled_argument hq ..).symm.trans (congrArg (fun w ↦ eval w q) he.symm)
  exact MvPolynomial.funext fun v ↦ hs.closure (continuous_eval _) (continuous_eval _) (hd v)

theorem quartic_sos_at_pole_zero {p : MvPolynomial (Fin 3) ℝ} (hd : p.IsHomogeneous 4)
    (hzero : eval ![0,0,1] p = 0) (hn : ∀ x, 0 ≤ eval x p) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ q : Fin r → MvPolynomial (Fin 3) ℝ,
      (∀ i, (q i).IsHomogeneous 2) ∧ p = ∑ i, (q i)^2 := by
  classical
  obtain ⟨a,b,c,da,db,dc,hp,ha,hc,hdet⟩ := quartic_pencil_at_zero hd hzero hn
  obtain ⟨m,u,v,h₁,h₂,h₃,du,dv⟩ := line_matrix_sos a b c ha hc hdet
  let deg : Fin 2 → ℕ := ![1,2]
  let V : Fin 2 → Fin m → Polynomial ℝ := ![u,v]
  have hdeg (j : Fin 2) (i : Fin m) : (V j i).natDegree ≤ deg j := by
    fin_cases j
    · change (u i).natDegree ≤ 1; have := (du i).trans da; omega
    · change (v i).natDegree ≤ 2; have := (dv i).trans dc; omega
  obtain ⟨r,hr,W,dW,hW⟩ := compress_polynomial_rows deg V hdeg
  have ha' : a = ∑ i, (W 0 i)^2 := by simpa [V,sq] using h₁.trans (by simpa [V,sq] using (hW 0 0).symm)
  have hb' : b = ∑ i, W 0 i * W 1 i := h₂.trans (hW 0 1).symm
  have hc' : c = ∑ i, (W 1 i)^2 := by simpa [V,sq] using h₃.trans (by simpa [V,sq] using (hW 1 1).symm)
  let q (i : Fin r) := X 2 * binaryLift 1 (W 0 i) + binaryLift 2 (W 1 i)
  have hq (i : Fin r) : (q i).IsHomogeneous 2 :=
    ((isHomogeneous_X (R := ℝ) (2:Fin 3)).mul (homogeneous_binaryLift 1 _)).add (homogeneous_binaryLift 2 _)
  refine ⟨r,by simpa [deg,Fin.sum_univ_two] using hr,q,hq,?_⟩
  apply ternary_ext_chart hd (IsHomogeneous.sum _ _ _ (fun i _ ↦ (hq i).pow 2))
  intro x z
  rw [hp,ha',hb',hc',map_sum]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_mul, q, map_pow,
    map_add,map_mul,eval_X,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero]
  have h₀ (i : Fin r) := eval_binaryLift (d := 1) (W 0 i) (dW 0 i) x z
  have h₁' (i : Fin r) := eval_binaryLift (d := 2) (W 1 i) (dW 1 i) x z
  simp only [h₀, h₁']
  rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change _ = (z * (W 0 i).eval x + (W 1 i).eval x) ^ 2
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
