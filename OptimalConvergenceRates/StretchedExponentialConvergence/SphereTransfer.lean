import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Bridge
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer.Rate

/-!
# Stretched-exponential convergence for sphere SOS

An even homogeneous sphere objective is extended to a larger cube with a radial penalty.
The Hessian condition at all spherical local minima transfers to every local minimum of
the cosine lift. The existing cube theorem then gives a cubic curvature scale. A cube
certificate of full degree `2*r` transfers to sphere root degree `r`.

The public sphere hierarchy statements are in the parent `MainResults.lean`, alongside
the conditioned and Hessian-condition cube results.
-/
