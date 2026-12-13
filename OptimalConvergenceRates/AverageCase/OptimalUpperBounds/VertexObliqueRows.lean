import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRealLineJets
import Mathlib.Data.Fin.Rev

/-! Changing the transverse vector at a weak direction. The first mixed
coefficient adds a multiple of the pure row when the normal is replaced
by the other oblique axis. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertexJets_pure (f : E → ℝ) (x u v : E) (k : ℕ) :
    vertexJets f u v k x 0 = iteratedFDeriv ℝ k f x (fun _ ↦ u)/(k.factorial : ℝ) := by
  have he : vertexAxes u v k 0 = fun _ ↦ u := by funext i; simp [vertexAxes,i.isLt]
  simp [vertexJets,vertexRows,he]

theorem vertexJets_reverse {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (u v : E) (k : ℕ) (i : Fin (k+1)) :
    vertexJets f u v k x i = vertexJets f v u k x i.rev := by
  have hi : i.val ≤ k := by omega
  have he : vertexAxes v u k i.rev.val ∘ Fin.revPerm = vertexAxes u v k i.val := by
    funext j
    simp only [Function.comp_apply,Fin.revPerm_apply,vertexAxes,Fin.val_rev]
    have hj := j.isLt
    split <;> split <;> first | rfl | omega
  have h := hf.contDiffAt.iteratedFDeriv_comp_perm (vertexAxes v u k i.rev.val) Fin.revPerm
  rw [he] at h
  simp only [vertexJets,vertexRows,h,Fin.val_rev]
  congr 1
  rw [show k+1-(i.val+1)=k-i.val by omega,show k-(k-i.val)=i.val by omega,mul_comm]

theorem vertexJets_first_normal (f : E → ℝ) (x u n : E) (α β : ℝ) (j : ℕ) :
    vertexJets f u (α • u+β • n) (j+1) x 1 =
      ((j : ℝ)+1)*α*vertexJets f u n (j+1) x 0+β*vertexJets f u n (j+1) x 1 := by
  let T := iteratedFDeriv ℝ (j+1) f x
  let w : Fin (j+1) → E := fun _ ↦ u
  have haxis (v : E) : vertexAxes u v (j+1) 1 = Function.update w (Fin.last j) v := by
    funext i
    by_cases h : i=Fin.last j
    · simp [vertexAxes,h]
    · have hlt : i.val < j := by
        have hn : i.val ≠ j := fun he ↦ h (Fin.ext (by simpa using he))
        omega
      simp [vertexAxes,Function.update_of_ne h,hlt,w]
  have hself : Function.update w (Fin.last j) u = w := Function.update_eq_self _ _
  have ht := T.map_update_add w (Fin.last j) (α • u) (β • n)
  rw [T.map_update_smul,T.map_update_smul,hself,←haxis,←haxis] at ht
  change T (vertexAxes u (α • u+β • n) (j+1) 1)=α*T w+β*T (vertexAxes u n (j+1) 1) at ht
  rw [vertexJets_pure]
  simp only [vertexJets,vertexRows,Fin.val_one, Nat.add_sub_cancel, Nat.factorial_one,Nat.cast_one,mul_one]
  change T (vertexAxes u (α • u+β • n) (j+1) 1)/(j.factorial : ℝ) =
    ((j : ℝ)+1)*α*(T w/((j+1).factorial : ℝ))+β*(T (vertexAxes u n (j+1) 1)/(j.factorial : ℝ))
  rw [ht,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp <;> ring

theorem vertex_oblique_quartic (q r : Fin 5 → ℝ) (α β : ℝ)
    (h : ∀ t : ℝ, binaryQuarticValue r 1 t = binaryQuarticValue q (1+α*t) (β*t)) :
    r 2=6*α^2*q 0+3*α*β*q 1+β^2*q 2 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  unfold binaryQuarticValue at h₀ h₁ h₂ h₃ h₄
  linear_combination (2/3)*h₁+(2/3)*h₂-(1/24)*h₃-(1/24)*h₄-(5/4)*h₀

theorem vertexJets_second_normal {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (u n : E) (α β : ℝ) :
    let q := vertexJets f u n 4 x
    vertexJets f u (α • u+β • n) 4 x 2 = 6*α^2*q 0+3*α*β*q 1+β^2*q 2 := by
  intro q
  apply vertex_oblique_quartic
  intro t
  rw [vertex_quartic_value hf,vertex_quartic_value hf]
  have he : (1 : ℝ) • u + t • (α • u+β • n) = (1+α*t) • u+(β*t) • n := by module
  rw [he]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
