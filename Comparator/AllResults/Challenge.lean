import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Notation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Order.LocalExtr

/-!
# The four sphere SOS results in the companion paper

This challenge imports only Mathlib. The holes specify proofs and two positive numerical
constants supplied by the solution. The SOS hierarchy, probability law, Choi–Lam polynomial,
and local Hessian condition are defined here.
-/

open MvPolynomial Finset MeasureTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

namespace OptimalConvergenceRates

namespace SphereBallTransfers

/-- The quadratic form `x_0^2 + ... + x_{m-1}^2`. -/
def sphereQuadratic (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, (X i) ^ 2

/-- The defining polynomial for the unit sphere: `sum_i x_i^2 - 1`. -/
def sphereRelation (m : ℕ) : MvPolynomial (Fin m) ℝ :=
  sphereQuadratic m - 1

/-- The unit sphere as a subset of coordinate space. -/
def sphereSet (m : ℕ) : Set (Fin m → ℝ) :=
  {x | MvPolynomial.eval x (sphereQuadratic m) = 1}

/-- A degree-`k` SOS certificate for `p` modulo the unit-sphere equation. -/
def SphereSOSMod {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (q : Fin N → MvPolynomial (Fin m) ℝ) (h : MvPolynomial (Fin m) ℝ),
    p = (∑ j : Fin N, (q j) ^ 2) + sphereRelation m * h ∧
    ∀ j : Fin N, (q j).totalDegree ≤ k

end SphereBallTransfers

namespace QuarticConvergence

open SphereBallTransfers

variable {n : ℕ}

/-- Values of a polynomial on the unit sphere. -/
def sphereValueSet (p : MvPolynomial (Fin n) ℝ) : Set ℝ :=
  (fun x ↦ MvPolynomial.eval x p) '' sphereSet n

/-- The infimum of a polynomial on the unit sphere. -/
def spherePolyMin (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sInf (sphereValueSet p)

/-- The supremum of a polynomial on the unit sphere. -/
def spherePolyMax (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  sSup (sphereValueSet p)

/-- Feasible lower bounds at sphere SOS root degree `r`. -/
def sphereSOSFeasible (f : MvPolynomial (Fin n) ℝ) (r : ℕ) : Set ℝ :=
  {l | SphereSOSMod (f - MvPolynomial.C l) r}

open Classical in
/-- The sphere SOS lower bound, with bottom for an empty feasible set. -/
def sphereSOSBound (f : MvPolynomial (Fin n) ℝ) (r : ℕ) : WithBot ℝ :=
  if _h : (sphereSOSFeasible f r).Nonempty then ↑(sSup (sphereSOSFeasible f r)) else ⊥

end QuarticConvergence

namespace AverageCase

open QuarticConvergence

namespace Kostlan

/-- Multi-indices of ordinary monomials of total degree `D` in `n` variables. -/
abbrev MonomialIndex (n D : ℕ) :=
  {a : Fin n → Fin (D + 1) // ∑ i, (a i).val = D}

/-- Homogeneous degree-`D` forms in `n` variables, represented by ordinary monomial
coefficients. -/
abbrev Form (n D : ℕ) := MonomialIndex n D → ℝ

/-- The ordinary monomial associated with a homogeneous multi-index. -/
def monomial {n D : ℕ} (a : MonomialIndex n D) : MvPolynomial (Fin n) ℝ :=
  ∏ i, X i ^ (a.1 i).val

namespace Form

/-- Convert ordinary monomial coefficients to an `MvPolynomial`. -/
def toMvPolynomial {n D : ℕ} (G : Form n D) : MvPolynomial (Fin n) ℝ :=
  ∑ a, C (G a) * monomial a

end Form

/-- The variance `D! / a!` of the ordinary monomial coefficient indexed by `a`. -/
def variance {n D : ℕ} (a : MonomialIndex n D) : NNReal :=
  (Nat.factorial D : NNReal) / ∏ i, (Nat.factorial (a.1 i).val : NNReal)

/-- The Kostlan law on degree-`D` forms in `n` variables. -/
def law (n D : ℕ) : Measure (Form n D) :=
  Measure.pi fun a ↦ ProbabilityTheory.gaussianReal 0 (variance a)

namespace Form

/-- The Bombieri--Weyl norm in ordinary monomial coordinates. -/
def bwNorm {n D : ℕ} (G : Form n D) : ℝ :=
  Real.sqrt (∑ a, G a ^ 2 / (variance a : ℝ))

/-- Bombieri--Weyl normalization, totalized to zero at the zero form. -/
def bwNormalize {n D : ℕ} (G : Form n D) : Form n D :=
  fun a ↦ G a / G.bwNorm

end Form
end Kostlan

/-- The error of the order-`s` sphere SOS lower bound. -/
def sphereSOSError {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : ℕ) : ℝ :=
  spherePolyMin p - sSup (sphereSOSFeasible p s)

namespace OptimalUpperBounds

def orderLog (s : ℕ) : ℝ := 1 + Real.log ((s : ℝ) + 2)

end OptimalUpperBounds

namespace OptimalBounds

open Kostlan OptimalUpperBounds

def rawMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s]

def normalizedMeanGap (n D s : ℕ) : ℝ :=
  (law n D)[fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s]

/-- Result 1. Sharp two-sided mean error for the raw and normalized Kostlan models. -/
theorem kostlan_raw_and_normalized_meanGap_sharp_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s)
        (law n D) ∧
      c / ((s : ℝ) + 1) ^ 32 ≤ rawMeanGap n D s ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 ∧
      c / ((s : ℝ) + 1) ^ 32 ≤ normalizedMeanGap n D s ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 := by
  sorry

end OptimalBounds
end AverageCase

namespace QuarticConvergence

/-- Result 2. Fixed-degree worst-case error on the sphere. -/
theorem sphereFixedDegreeQuarticRate_lasserreError {n d : ℕ} (hn : 3 ≤ n) :
    ∃ (C : ℝ) (r₀ : ℕ),
      0 < C ∧ 0 < r₀ ∧
      ∀ (f : MvPolynomial (Fin n) ℝ) (r : ℕ),
        f.totalDegree ≤ d → r₀ ≤ r →
          ∃ b : ℝ,
            sphereSOSBound f r = (b : WithBot ℝ) ∧
            0 ≤ spherePolyMin f - b ∧
            spherePolyMin f - b ≤
              C * (spherePolyMax f - spherePolyMin f) /
                (r : ℝ) ^ 4 := by
  sorry

end QuarticConvergence

namespace AverageCase.OptimalUpperBounds

/-- The binary two-squares result used for the circle case of result 2. -/
theorem binary_form_two_squares {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hd : p.IsHomogeneous (2 * d)) (hp : ∀ x, 0 ≤ MvPolynomial.eval x p) :
    ∃ a b : MvPolynomial (Fin 2) ℝ,
      a.IsHomogeneous d ∧ b.IsHomogeneous d ∧ p = a ^ 2 + b ^ 2 := by
  sorry

end AverageCase.OptimalUpperBounds

namespace AverageCase

open SphereBallTransfers

/-- The paper's lifted Choi–Lam polynomial, in its coordinate order. -/
def liftedChoiLam {n : ℕ} (hn : 5 ≤ n) : MvPolynomial (Fin n) ℝ :=
  let x (i : Fin 5) : MvPolynomial (Fin n) ℝ := X (i.castLE hn)
  x 3 ^ 4 + x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2
    - 4 * x 0 * x 1 * x 2 * x 3

/-- Result 3. Matching quartic bounds for the explicit polynomial on every sphere
of dimension at least four. -/
theorem liftedChoiLam_error_quartic {n : ℕ} (hn : 5 ≤ n) :
    ∃ (c C : ℝ) (s₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ ∀ s ≥ s₀,
      c / (s : ℝ) ^ 4 ≤ sphereSOSError (liftedChoiLam hn) s ∧
      sphereSOSError (liftedChoiLam hn) s ≤ C / (s : ℝ) ^ 4 := by
  sorry

namespace Kostlan

def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

def tangentProject {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ y i - dot x y * x i

def Form.ambientGradient {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ MvPolynomial.eval x (pderiv i G.toMvPolynomial)

def Form.ambientHessian {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j ↦ MvPolynomial.eval x (pderiv j (pderiv i G.toMvPolynomial))

def Form.radialDerivative {n D : ℕ} (G : Form n D) (x : Fin n → ℝ) : ℝ :=
  dot x (G.ambientGradient x)

def Form.tangentHessianApply {n D : ℕ} (G : Form n D) (x v : Fin n → ℝ) : Fin n → ℝ :=
  let w := tangentProject x v
  tangentProject x fun i ↦
    ∑ j, (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) * w j

end Kostlan

namespace UpperBounds

def sphereLocalMinimizerSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ sphereSet n ∧ IsLocalMinOn (fun y ↦ MvPolynomial.eval y p) (sphereSet n) x}

end UpperBounds
end AverageCase

namespace StretchedExponentialConvergence

namespace SphereTransfer

open AverageCase.Kostlan AverageCase.UpperBounds

/-- A common tangential Hessian lower bound at every local minimum on the sphere. -/
def SphereLocalMinHessian {n D : ℕ} (G : Form n D) (t : ℝ) : Prop :=
  ∀ u ∈ sphereLocalMinimizerSet G.toMvPolynomial, ∀ v : Fin n → ℝ,
    dot u v = 0 → t * (∑ i, v i ^ 2) ≤ dot (G.tangentHessianApply u v) v

end SphereTransfer

def sphereStretchedExponentialAmplitude (n d : ℕ) (ξ : ℝ) : ℝ := by
  sorry

def sphereStretchedExponentialDecay (n d : ℕ) (ξ : ℝ) : ℝ := by
  sorry

theorem sphereStretchedExponentialAmplitude_pos {n : ℕ} (d : ℕ) {ξ : ℝ}
    (hn : 1 ≤ n) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < sphereStretchedExponentialAmplitude n d ξ := by
  sorry

theorem sphereStretchedExponentialDecay_pos {n : ℕ} (d : ℕ) (ξ : ℝ) (hn : 1 ≤ n) :
    0 < sphereStretchedExponentialDecay n d ξ := by
  sorry

/-- Result 4. Stretched-exponential convergence for a unit Bombieri–Weyl form. -/
theorem stretchedExponential_hierarchy_sphere_bwNorm {n d r : ℕ} {t ξ : ℝ}
    (G : AverageCase.Kostlan.Form n (2 * d)) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hBW : G.bwNorm = 1) (hcond : SphereTransfer.SphereLocalMinHessian G t)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2)
    (hr : n * max (2 * d) 4 ≤ r) :
    let A := sphereStretchedExponentialAmplitude n d ξ
    let c := sphereStretchedExponentialDecay n d ξ
    ∃ b : ℝ, QuarticConvergence.sphereSOSBound G.toMvPolynomial r = (b : WithBot ℝ) ∧
      0 ≤ QuarticConvergence.spherePolyMin G.toMvPolynomial - b ∧
      QuarticConvergence.spherePolyMin G.toMvPolynomial - b ≤ A / t ^ (11 * n + 3) *
        Real.exp (-c * ((r : ℝ) * t ^ 3) ^ (1 - ξ)) := by
  sorry

end StretchedExponentialConvergence
end OptimalConvergenceRates

end
