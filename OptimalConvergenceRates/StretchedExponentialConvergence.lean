import OptimalConvergenceRates.StretchedExponentialConvergence.MainResults
import OptimalConvergenceRates.StretchedExponentialConvergence.ChebyshevCompatibility
import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
import OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

/-
# Stretched-exponential convergence for cube and sphere hierarchies

The public certificate and hierarchy theorems have both Fourier-norm and supremum-norm
versions, explicit uniform parameters, and corrected exponent `1 - ξ`.
The HessianInvariant extension derives all conditioning from the Hessian at every
local minimum and proves a uniform cubic dependence on the curvature parameter.
The SphereTransfer extension proves the corresponding sphere SOS bound for even forms
from the intrinsic Hessian at every spherical local minimum.
-/
