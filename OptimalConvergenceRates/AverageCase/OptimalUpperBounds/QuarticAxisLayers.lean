import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerFirstLayer
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineFields

/-! The leading and first normal coefficients of both components of the
quartic gradient at either chosen angular minimum. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def axialPower (e : Bool) (k : ℕ) : ℕ × ℕ := if e then (k,0) else (0,k)
def normalCubicPower (e : Bool) : ℕ × ℕ := if e then (2,1) else (1,2)
def tangentComponent (e : Bool) (g : WienerPair) := if e then g.1 else g.2
def normalComponent (e : Bool) (g : WienerPair) := if e then g.2 else g.1

def cubicMonomials (u v w q : ℝ) : ℝ[X] :=
  monomial 3 u+monomial 2 v+monomial 1 w+monomial 0 q

theorem twoLine_gradient_cubics (a b c α β : ℝ) :
    let Q := twoLineQuartic a b c α β
    Q.derivative=cubicMonomials (4*a) (3*α*a) (2*c) (β*b) ∧
    transverseQuarticDerivative Q=cubicMonomials (α*a) (2*c) (3*β*b) (4*b) := by
  intro Q
  constructor <;> apply Polynomial.funext <;> intro x <;>
    simp [Q,twoLineQuartic,cubicMonomials,transverseQuarticDerivative,derivative_mul,derivative_pow,eval_monomial] <;> ring

theorem twoLine_gradient_layers (e : Bool) (a b c α β : ℝ) :
    let Q := twoLineQuartic a b c α β
    let g := homogeneousGradient 4 Q
    let m := if e then a else b
    let k := if e then α else β
    wienerAxis e (tangentComponent e g)=(4*m) • seriesMonomial (axialPower e 3) ∧
    wienerAxis e (normalComponent e g)=(k*m) • seriesMonomial (axialPower e 3) ∧
    firstLayer e (tangentComponent e g)=(3*k*m) • seriesMonomial (normalCubicPower e) ∧
    firstLayer e (normalComponent e g)=(2*c) • seriesMonomial (normalCubicPower e) := by
  intro Q g m k
  have hQ : Q.natDegree ≤ 4 := by
    dsimp [Q,twoLineQuartic]
    apply (natDegree_add_le ..).trans (max_le _ (by simp))
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by simp)))
    apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by simp)))
    apply (natDegree_add_le ..).trans (max_le _ _) <;> apply (natDegree_C_mul_le ..).trans <;> simp
  have hh := twoLine_gradient_cubics a b c α β
  dsimp only [g]
  rw [homogeneousGradient_quartic Q hQ,hh.1,hh.2]
  simp only [cubicMonomials,map_add,homogeneousWiener_monomial]
  cases e <;> norm_num [m,k,tangentComponent,normalComponent,wienerAxis_monomial,
    axialPower,normalCubicPower,onWienerAxis,normalDegree]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
