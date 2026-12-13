import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTransverseTaylor

/-! Completing the retained transverse square by divided differences. The
restriction to the affine minimizing line is univariate. The only other
term left by the completion is the square of a small divided difference. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseDividedSlope {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y w : α) : α :=
  let q := y^2+y*w+w^2
  let r := y^3+y^2*w+y*w^2+w^3
  x*(c 2 3*q+c 3 2*x*(y+w)+c 4 1*x^2)+(c 1 1+c 1 2*(y+w)+c 1 3*q+c 1 4*r)

def transverseLineRestriction {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x w : α) : α :=
  x^2*(vertexTransverseQuadratic c x w+vertexTransverseFifth c x w)+x*vertexTransverseLinear c w

theorem transverse_affine_difference {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (x y w : α)
    (hw : 2*c 2 2*w= -(c 3 1*x+c 2 1)) :
    transverseLineRestriction c x y =
      x^2*c 2 2*(y-w)^2+x*(y-w)*transverseDividedSlope c x y w+transverseLineRestriction c x w := by
  simp only [transverseLineRestriction,vertexTransverseQuadratic,vertexTransverseFifth,vertexTransverseLinear,
    transverseDividedSlope,sum_range_succ,sum_range_zero]
  norm_num
  linear_combination x^2*(y-w)*hw

theorem transverse_affine_square {α : Type*} [CommRing α] (c : ℕ → ℕ → α) (σ k x y w : α)
    (hw : 2*c 2 2*w= -(c 3 1*x+c 2 1)) (hσ : c 2 2=σ^2) (hk : 2*σ*k=1) :
    let d := k*transverseDividedSlope c x y w
    transverseLineRestriction c x y = (σ*x*(y-w)+d)^2+transverseLineRestriction c x w-d^2 := by
  intro d
  rw [transverse_affine_difference c x y w hw,hσ]
  dsimp only [d]
  linear_combination -(x*(y-w)*transverseDividedSlope c x y w)*hk

def transverseGraph {α : Type*} [CommRing α] (α₁ β x : α) := -(α₁*x+β)

theorem transverse_graph_center {α : Type*} [CommRing α] {c : ℕ → ℕ → α} {α₁ β : α}
    (hα : 2*c 2 2*α₁=c 3 1) (hβ : 2*c 2 2*β=c 2 1) (x : α) :
    2*c 2 2*transverseGraph α₁ β x= -(c 3 1*x+c 2 1) := by
  unfold transverseGraph
  linear_combination -x*hα-hβ

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
