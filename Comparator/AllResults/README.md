# Checking the paper’s four results

The [challenge](Challenge.lean) imports only Mathlib. It defines the SOS hierarchy, the
Kostlan law and normalization, the lifted Choi–Lam quartic, and the spherical Hessian at
local minima. The [solution](Solution.lean) imports the production proofs. The first four
theorems in the [configuration](comparator.json) are the declarations quoted in the
[repository README](../../README.md).

| README result | Theorem checked | Additional proofs checked |
| --- | --- | --- |
| Sharp mean error | `kostlan_raw_and_normalized_meanGap_sharp_thirtyTwo` | Both integrability statements and both pairs of bounds belong to this theorem. |
| Worst-case quartic upper bound | `sphereFixedDegreeQuarticRate_lasserreError` | `binary_form_two_squares` supplies the circle case described in the README. |
| Lifted Choi–Lam quartic | `liftedChoiLam_error_quartic` | The challenge fixes the polynomial explicitly. The theorem gives positive constants for both $1/s^4$ bounds on every sphere of dimension at least four. |
| Local-conditioning bound for unit Bombieri–Weyl norm | `stretchedExponential_hierarchy_sphere_bwNorm` | `sphereStretchedExponentialAmplitude_pos` and `sphereStretchedExponentialDecay_pos` give positive amplitude and decay coefficients. |

The challenge leaves the values of the two stretched-exponential coefficients to the
solution. Their types fix which parameters they can depend on. Comparator
checks the implementations and the positivity proofs, with `propext`, `Quot.sound`, and
`Classical.choice` as the permitted axioms. The verification replays the proofs with Lean
and NanoDa.

From the repository root, with Elan, Git, and Cargo on your path, run

```sh
./scripts/verify-comparator.sh
```

Set `COMPARATOR_CACHE` to a directory to reuse the verification tools on later runs. The
[manual GitHub Actions workflow](../../.github/workflows/comparator.yml) runs the same check
with Landrun isolation.
