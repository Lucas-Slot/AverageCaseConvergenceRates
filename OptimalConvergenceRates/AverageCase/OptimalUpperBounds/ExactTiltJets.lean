import OptimalConvergenceRates.AverageCase.Kostlan.FullProjectiveJet
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ChartTaylorCoordinates

/-! Exact linear tilt coordinates on a translated projective chart. These are
genuine variations of the homogeneous objective in its full Gaussian jet block. -/

noncomputable section

open Finset MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def linearTiltJet {n d : ℕ} (hd : 1 ≤ 2*d) (i : Fin n) : JetSpace n (2*d) :=
  ⟨X i,(mem_restrictTotalDegree _ _ _).mpr (by simpa only [totalDegree_X] using hd)⟩

def tiltObjective {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n) (i : Fin n) :
    Form (n+1) (2*d) := (fullProjectiveJet x U).symm (linearTiltJet hd i)

def exactTiltCoordinate {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i : Fin n) (w : Fin n → ℝ) := affineProjectiveValue (tiltObjective hd x U i) (x+U w)

theorem exactTiltCoordinate_formula {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i : Fin n) (w : Fin n → ℝ) :
    exactTiltCoordinate hd x U i w =
      eval w (jetMul (rationalDenominator d x U : MvPowerSeries _ ℝ) (linearTiltJet hd i)).val /
        eval w (rationalDenominator d x U) :=
  fullProjectiveJet_realization x U _ w

/-- At every mixed order up to the ambient degree, the jet is the single
prescribed coordinate function. This includes mixed coordinates with hard directions. -/
theorem exactTiltCoordinate_jet {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i : Fin n) (l : List (Fin n)) (hl : l.length ≤ 2*d) :
    mixedPartial l (exactTiltCoordinate hd x U i) 0 =
      (partialMultiplicity l 0 : ℝ) * (X i : MvPolynomial _ ℝ).coeff (partialExponent l) := by
  rw [show exactTiltCoordinate hd x U i = (fun w ↦ affineProjectiveValue (tiltObjective hd x U i) (x+U w)) from rfl,
    projectiveTaylorBlock_mixedPartial (le_refl _) _ _ _ l hl, ← fullProjectiveJet_coordinates]
  simp only [tiltObjective,LinearEquiv.apply_symm_apply]
  change _ * (X i : MvPolynomial _ ℝ).coeff (tangentExponent (partialJetIndex _ l hl).val) = _
  rw [partialJetIndex_exponent]

theorem exactTiltCoordinate_gradient {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U : ChartFrame n)
    (i j : Fin n) :
    coordinatePartial j (exactTiltCoordinate hd x U i) 0 = if i = j then 1 else 0 := by
  have H := exactTiltCoordinate_jet hd x U i [j] (by simpa using hd)
  simpa [mixedPartial,partialExponent,partialMultiplicity,coeff_X',Finsupp.single_left_inj Nat.one_ne_zero,eq_comm] using H

/-- With the other full jet coordinates held fixed, the dependence on any selected slopes
is exactly affine in the new physical coordinates at every point. -/
theorem exactTiltObjective_variation {n d : ℕ} {I : Type*} [Fintype I] (hd : 1 ≤ 2*d)
    (G : Form (n+1) (2*d)) (x : Fin n → ℝ) (U : ChartFrame n) (j : I → Fin n)
    (a : I → ℝ) (w : Fin n → ℝ) :
    affineProjectiveValue (G + ∑ k, a k • tiltObjective hd x U (j k)) (x+U w) =
      affineProjectiveValue G (x+U w) + ∑ k, a k * exactTiltCoordinate hd x U (j k) w := by
  simp only [affineProjectiveValue,exactTiltCoordinate,map_add,map_sum,map_smul,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,add_div,Finset.sum_div,mul_div_assoc]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
