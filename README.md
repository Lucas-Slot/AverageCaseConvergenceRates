# Average-case bounds for sum-of-squares representations

This repository contains Lean 4 formalizations of four results from
*Positive polynomials on the sphere: average-case degree bounds for sum-of-squares representations*
by **Lorenzo Baldi, Khazhgali Kozhasov and Lucas Slot**.

The files in this repository, including this README, were generated (semi)automatically.

Development began with a full copy of Lucas Slot’s *OptimalConvergenceRates* at commit
`8a7ad20`. This paper companion publishes selected source files from that project together
with the new formalizations. The upstream project already contained the
worst-case $k^{-4}$ upper bound on the sphere (Section 2) and the certificate-degree bound
that gives the matching error lower bound for the lifted Choi–Lam quartic on $S^4$ (Section 3).
[Upstream source and development history](https://github.com/Lucas-Slot/OptimalConvergenceRates/tree/8a7ad20a000c4644594ef410898f2565a70270ec)

The two new results are the sharp exponent $32$ for the mean SOS error of Kostlan forms
(Section 1) and the stretched-exponential sphere bound under local conditioning (Section 4).
The latter adapts Francis Bach and Alessandro Rudi’s proof for trigonometric polynomials on
the torus, using a lower bound on the spherical Hessian at every local minimizer.
[Bach and Rudi, *Exponential Convergence of Sum-of-Squares Hierarchies for Trigonometric Polynomials* (2023)](https://doi.org/10.1137/22M1540818)

## Building and navigating the project

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake exe cache get
lake build OptimalConvergenceRates
```

The [toolchain file](lean-toolchain) pins the Lean version. The excerpts give theorem statements,
rate constants, and positivity lemmas in their source namespaces. The source links open the
corresponding Lean declarations.

To check the four statements against the independent [Comparator challenge](Comparator/AllResults/README.md)
and replay their proofs with Lean and NanoDa, run

```sh
./scripts/verify-comparator.sh
```

## Contents

[Definitions and degree conventions](#definitions-and-degree-conventions)

1. [Sharp mean error for Kostlan forms](#1-sharp-mean-error-for-kostlan-forms)
2. [Worst-case quartic upper bound](#2-worst-case-quartic-upper-bound)
3. [Lifted Choi-Lam quartic](#3-lifted-choi-lam-quartic)
4. [Sphere upper bound under local conditioning](#4-sphere-upper-bound-under-local-conditioning)

## Definitions and degree conventions

**The SOS hierarchy on the sphere.** Let $F$ be a homogeneous polynomial of degree $2d$ in
$n+1$ real variables, and put $F_{\min}=\min_{x\in S^n}F(x)$. At order $k\ge d$, the
hierarchy seeks the largest lower bound on $F_{\min}$ that can be certified by squares of
polynomials of degree at most $k$. The truncated sphere preordering $\mathcal{T}_{\le 2k}$
consists of polynomials of the form

```math
\sum_j h_j(x)^2 + (1-\lVert x\rVert_2^2) q(x),
\qquad \deg h_j \le k, \quad \deg q \le 2k-2.
```

The second term vanishes on the sphere. The SOS lower bound is

```math
\mathrm{sos}_k(F) = \sup \lbrace \lambda \in \mathbb{R} \mid
F - \lambda \lVert x\rVert_2^{2d} \in \mathcal{T}_{\le 2k} \rbrace.
```

The SOS error is $`\mathrm{err}_k(F) = F_{\min} - \mathrm{sos}_k(F)`$. Lean subtracts the
constant $\lambda$. The difference $\lambda(\lVert x\rVert_2^{2d}-1)$ is divisible by the
sphere equation and has degree at most $2k$, so both shifts give the same feasible lower bounds.
In the snippets, `n` counts ambient variables (the paper's $n+1$), and `s` or
`r` is the paper's order $k$. The real number `b` in a statement about `sphereSOSBound` is
the SOS lower bound. [Sphere hierarchy](OptimalConvergenceRates/QuarticConvergence/Sphere/Hierarchy.lean#L23) · [Certificate degrees](OptimalConvergenceRates/AverageCase/OptimalBoundsCommon.lean#L20) · [Sphere SOS error](OptimalConvergenceRates/AverageCase/SphereGap.lean#L18)

**The Kostlan polynomial.** For a multi-index $\alpha=(\alpha_0,\ldots,\alpha_n)$ with
$|\alpha|=2d$, set $\binom{2d}{\alpha}=\frac{(2d)!}{\prod_i \alpha_i!}$.
For independent standard Gaussian variables $\xi_\alpha$, the Kostlan form is

```math
F(x) = \sum_{|\alpha|=2d} F_\alpha x^\alpha,
\qquad F_\alpha = \sqrt{\binom{2d}{\alpha}} \xi_\alpha.
```

These coefficients give a standard Gaussian in the Bombieri–Weyl inner product, with
$\lVert F\rVert_{\mathrm{BW}}^2=\sum_{|\alpha|=2d} F_\alpha^2/\binom{2d}{\alpha}$. The normalized
Kostlan form is $F/\lVert F\rVert_{\mathrm{BW}}$ almost surely. Lean's `law n D` samples a form
of total degree `D`, and `bwNormalize` takes its direction in the Bombieri–Weyl norm.
[Kostlan law](OptimalConvergenceRates/AverageCase/Kostlan/Law.lean#L31) · [Bombieri–Weyl norm](OptimalConvergenceRates/AverageCase/Kostlan/BombieriWeyl.lean#L19) · [Normalization](OptimalConvergenceRates/AverageCase/Kostlan/BombieriWeyl.lean#L80)

## 1. Sharp mean error for Kostlan forms

**Result.** Fix $n\ge3$ and $d\ge2$. For a Kostlan form $F$ of degree $2d$ on $S^n$,
there are $C_1,C_2,L>0$ and $k_0$, depending only on $n,d$, such that

```math
\frac{C_2}{k^{32}} \le \mathbb{E}[\mathrm{err}_k(F)]
\le C_1 \frac{(\log k)^L}{k^{32}}
\qquad (k \ge k_0).
```

The hypotheses matter for the positive lower bound. For example, a quadratic form already
has zero error at order one, since subtracting its smallest eigenvalue times
$\lVert x\rVert_2^2$ leaves a sum of squares of linear forms.

The Lean theorem proves integrability and both bounds for the original Gaussian form and its
Bombieri–Weyl normalization. It uses $s+1$ and the factor $1+\log(s+2)$, called `orderLog s` in
Lean. These shifts are absorbed into the constants for large $s$. The theorem supplies positive
witnesses `c`, `C`, and `s₀`. Its exponent `L` is a natural number. Since `1 ≤ orderLog s`,
one can take `L + 1` for a strictly positive exponent.
[Mean errors](OptimalConvergenceRates/AverageCase/OptimalBoundsCommon.lean#L41) · [Logarithmic factor](OptimalConvergenceRates/AverageCase/OptimalUpperBounds/ResolutionChoice.lean#L12)

```lean
def orderLog (s : ℕ) : ℝ := 1 + Real.log ((s : ℝ) + 2)

theorem one_le_orderLog (s : ℕ) : 1 ≤ orderLog s

example (s : ℕ) : 0 < orderLog s :=
  lt_of_lt_of_le zero_lt_one (one_le_orderLog s)
```

**Lean source** [AverageCase/OptimalBounds.lean](OptimalConvergenceRates/AverageCase/OptimalBounds.lean#L16)

```lean
theorem kostlan_raw_and_normalized_meanGap_sharp_thirtyTwo {n D : ℕ}
    (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (c C : ℝ) (L : ℕ), 0 < c ∧ 0 < C ∧ ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial s)
        (law n D) ∧
      c / ((s : ℝ) + 1) ^ 32 ≤ rawMeanGap n D s ∧
      rawMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 ∧
      c / ((s : ℝ) + 1) ^ 32 ≤ normalizedMeanGap n D s ∧
      normalizedMeanGap n D s ≤ C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32
```

## 2. Worst-case quartic upper bound

**Result.** For fixed $n,d$ there are $C>0$ and $k_0$ such that every form $F$ of degree
$2d$ on $S^n$ satisfies

```math
0 \le \mathrm{err}_k(F) \le C \frac{\lVert F\rVert_\infty}{k^4}
\qquad (k \ge k_0).
```

Here $\lVert F\rVert_\infty = \max_{x\in S^n} |F(x)|$. Lean proves the bound for all polynomials
of bounded total degree in at least three variables, with $F_{\max}-F_{\min}$ in the numerator.
For a degree-$2d$ form, take Lean's total-degree bound to be $2d$.
The paper's version follows from $F_{\max}-F_{\min}\le2\lVert F\rVert_\infty$.
Any fixed coefficient norm also works by norm
equivalence, with a constant depending on that norm. On $S^1$ the binary two-squares
theorem applied to $F-F_{\min}\lVert x\rVert_2^{2d}$ gives zero error for $k\ge d$.
On $S^0$ an even form takes the same value at both points and also has zero error for
$k\ge d$. [Binary two-squares theorem](OptimalConvergenceRates/AverageCase/OptimalUpperBounds/BinarySOS.lean#L148)

Lean chooses a positive prefactor `C` and a positive starting order `r₀` for each fixed `n` and `d`.

**Lean source** [QuarticConvergence/MainResults.lean](OptimalConvergenceRates/QuarticConvergence/MainResults.lean#L63) · [Original upper bound in OptimalConvergenceRates](https://github.com/Lucas-Slot/OptimalConvergenceRates/blob/8a7ad20a000c4644594ef410898f2565a70270ec/OptimalConvergenceRates/QuarticConvergence/MainResults.lean#L63)

```lean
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
                (r : ℝ) ^ 4
```

## 3. Lifted Choi-Lam quartic

**Result.** On $S^n$ with $n\ge4$, consider the quartic

```math
\mathrm{CL}^{+}(x_0,\ldots,x_n)
= x_3^4 + x_0^2 x_1^2 + x_1^2 x_2^2 + x_2^2 x_0^2 - 4 x_0 x_1 x_2 x_3.
```

Only the first four coordinates appear. For each such sphere there are $c,C>0$ and a
starting order $s_0$ such that

```math
\frac{c}{s^4} \le \mathrm{err}_s(\mathrm{CL}^{+}) \le \frac{C}{s^4}
\qquad (s \ge s_0).
```

The paper’s marked theorem is the lower inequality on $S^4$. On a larger sphere, setting
$x_5,\ldots,x_n$ to zero restricts any SOS certificate to $S^4$ at the same order. The
upper inequality follows from the worst-case bound in Section 2.

```lean
def liftedChoiLam {n : ℕ} (hn : 5 ≤ n) : MvPolynomial (Fin n) ℝ :=
  let x (i : Fin 5) : MvPolynomial (Fin n) ℝ := X (i.castLE hn)
  x 3 ^ 4 + x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2
    - 4 * x 0 * x 1 * x 2 * x 3

theorem liftedChoiLam_error_quartic {n : ℕ} (hn : 5 ≤ n) :
    ∃ (c C : ℝ) (s₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ ∀ s ≥ s₀,
      c / (s : ℝ) ^ 4 ≤ sphereSOSError (liftedChoiLam hn) s ∧
      sphereSOSError (liftedChoiLam hn) s ≤ C / (s : ℝ) ^ 4
```

In Lean, `5 ≤ n` means at least five ambient coordinates, so `n = 5` gives the paper’s
$S^4$. [Explicit polynomial](OptimalConvergenceRates/AverageCase/LiftedChoiLam.lean#L16) · [Two-sided theorem](OptimalConvergenceRates/AverageCase/LiftedChoiLam.lean#L77) · [Upstream certificate-degree lower bound](https://github.com/Lucas-Slot/OptimalConvergenceRates/blob/8a7ad20a000c4644594ef410898f2565a70270ec/OptimalConvergenceRates/QuarticConvergence/Sphere/ChoiLamComparison.lean#L131)

<details>
<summary>An explicit positive lower-bound constant</summary>

The proof takes `c = choiLamSeedConstant / 16` in every dimension. The factor $16=2^4$
converts the bound with denominator $(s+1)^4$ into the one with denominator $s^4$ for
$s\ge1$. [Seed definition and positivity](OptimalConvergenceRates/AverageCase/LowerBounds/ChoiLamSeed.lean#L49)

```lean
def choiLamSeedConstant : ℝ :=
  min 1 (min (schmInteriorEpsilon0 / 16)
    (schmInteriorLowerBoundConst4 ^ 4 / 512))

theorem choiLamSeedConstant_pos : 0 < choiLamSeedConstant

example : 0 < choiLamSeedConstant / 16 :=
  div_pos choiLamSeedConstant_pos (by norm_num)

def choiLamSeed (s : ℕ) : ℝ :=
  choiLamSeedConstant / ((s : ℝ) + 1) ^ 4

theorem choiLamSeed_pos (s : ℕ) : 0 < choiLamSeed s
```

The two inputs to the numerator come from the upstream Choi–Lam proof. The quartic degree
constant uses a positive error bound defined locally in that proof.
[Perturbation threshold](OptimalConvergenceRates/LowerDegreeBoundsSchmudgen/ChoiLam/Defs.lean#L39) · [Quartic degree constant](OptimalConvergenceRates/LowerDegreeBoundsSchmudgen/ChoiLam/WeightedJetComparison.lean#L378) · [Local error constant](OptimalConvergenceRates/LowerDegreeBoundsSchmudgen/ChoiLam/WeightedJetComparison.lean#L33)

```lean
def schmInteriorEpsilon0 : ℝ := (schmInteriorLowerBoundConst / 4) ^ 4

theorem schmInteriorEpsilon0_pos : 0 < schmInteriorEpsilon0

noncomputable def schmInteriorLowerBoundConst4 : ℝ :=
  min weightedJetGamma0
    (min 1 (Real.sqrt (choiLamSosDistance / (2 * degreeFourQuarterErrorConst))))

theorem schmInteriorLowerBoundConst4_pos : 0 < schmInteriorLowerBoundConst4
```

</details>

## 4. Sphere upper bound under local conditioning

**Result.** For positive $n,d$, let $\mathcal{C}(F)$ be the smallest eigenvalue of the
spherical Hessian over **all local minimizers** of $F$ on $S^n$. For every $\eta>1$ there are $`A,C,c,\mathcal{C}_0>0`$
and $k_0$, depending only on $n,d,\eta$, such that every degree-$2d$ form with
$`\lVert F\rVert_{\mathrm{BW}}=1`$ and $0<\mathcal{C}(F)\le\mathcal{C}_0$ satisfies

```math
\mathrm{err}_k(F) \le \frac{C}{\mathcal{C}(F)^A}
\exp(-c(k \mathcal{C}(F)^3)^{1/\eta})
\qquad (k \ge k_0).
```

Lean accepts any $0<t\le1$ that bounds the spherical Hessian below by $tI$ at every
local minimum. Take $\mathcal{C}_0=1$, $t=\mathcal{C}(F)$ and, in the paper's notation,
$k_0=(n+1)\max(2d,4)$. The formalized exponent is
$1-\xi$ with $0<\xi\le1/2$. For $1<\eta\le2$ take $\xi=1-1/\eta$. For $\eta>2$ the
$\xi=1/2$ estimate implies the stated rate. On $kt^3\ge1$ it gives at least the required
decay, and on $kt^3<1$ multiplying $C$ by $\exp(c)$ suffices.
[Spherical Hessian hypothesis](OptimalConvergenceRates/StretchedExponentialConvergence/SphereTransfer/GeometryInvariant.lean#L16)

The proof gives $A=11(n+1)+3$ for the power of $\mathcal{C}(F)$ in the paper’s notation.
Lean calls the multiplicative prefactor `A` and the exponential decay coefficient `c`. Both
are positive under the theorem’s hypotheses and depend only on `n`, `d`, and `ξ`.
[Sphere constants and positivity](OptimalConvergenceRates/StretchedExponentialConvergence/MainResults.lean#L451)

```lean
def sphereStretchedExponentialAmplitude (n d : ℕ) (ξ : ℝ) : ℝ :=
  let E := max (2 * d) 4
  let M := 2 * (4 * (n : ℝ)) ^ d + 2 * (d : ℝ) * (4 * (n : ℝ) + 1) ^ 2 + 1
  let U := 2 * Real.sqrt (((2 * E + 1) ^ n : ℕ) : ℝ) * M
  let κ := (1 / 2 : ℝ) ^ (d - 1)
  hessianInvariantAmplitude n E U ξ / κ ^ (11 * n + 3)

theorem sphereStretchedExponentialAmplitude_pos {n : ℕ} (d : ℕ) {ξ : ℝ}
    (hn : 1 ≤ n) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < sphereStretchedExponentialAmplitude n d ξ

def sphereStretchedExponentialDecay (n d : ℕ) (ξ : ℝ) : ℝ :=
  let E := max (2 * d) 4
  let M := 2 * (4 * (n : ℝ)) ^ d + 2 * (d : ℝ) * (4 * (n : ℝ) + 1) ^ 2 + 1
  let U := 2 * Real.sqrt (((2 * E + 1) ^ n : ℕ) : ℝ) * M
  let κ := (1 / 2 : ℝ) ^ (d - 1)
  hessianInvariantDecay n E U ξ * (2 * κ ^ 3) ^ (1 - ξ)

theorem sphereStretchedExponentialDecay_pos {n : ℕ} (d : ℕ) (ξ : ℝ) (hn : 1 ≤ n) :
    0 < sphereStretchedExponentialDecay n d ξ
```

**Lean source** [StretchedExponentialConvergence/MainResults.lean](OptimalConvergenceRates/StretchedExponentialConvergence/MainResults.lean#L496)

```lean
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
        Real.exp (-c * ((r : ℝ) * t ^ 3) ^ (1 - ξ))
```

<details>
<summary>Cube constants used in the sphere amplitude and decay coefficient</summary>

The sphere formulas use the cube rate at degree `E` and Fourier norm bound `U`.
[Cube constants and positivity](OptimalConvergenceRates/StretchedExponentialConvergence/MainResults.lean#L372)

```lean
def hessianInvariantAmplitude (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let K := HessianInvariant.hessianFactorCount n D U
  let Cg := HessianInvariant.hessianInvariantFactorAmplitude n D U η
  let B := HessianInvariant.hessianInvariantFactorBase n D U η
  HessianInvariant.uniformRateAmplitude n D U ξ K Cg B

theorem hessianInvariantAmplitude_pos {n : ℕ} (D : ℕ) {U ξ : ℝ}
    (hn : 1 ≤ n) (hU : 0 < U) (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1 / 2) :
    0 < hessianInvariantAmplitude n D U ξ

def hessianInvariantDecay (n D : ℕ) (U ξ : ℝ) : ℝ :=
  let η := ξ / (1 - ξ)
  let B := HessianInvariant.hessianInvariantFactorBase n D U η
  HessianInvariant.uniformDecayConstant n ξ B

theorem hessianInvariantDecay_pos {n : ℕ} (D : ℕ) (U ξ : ℝ) (hn : 1 ≤ n) :
    0 < hessianInvariantDecay n D U ξ
```

</details>
