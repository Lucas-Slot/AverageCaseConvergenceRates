import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentChord
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentError

/-! # The real angular model and signed quotient of the actual parent -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticSignedParentQuotient (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (a : ℝ) (H c T k v w : ℂ) (q : ℝ) : ℝ :=
  ellipticModelQuotient a H c T k v w q+(ellipticParentLaurentTail P p v (w,q)).re

def ellipticSignedBase (a : ℝ) (H c T v w : ℂ) : ℝ :=
  2*(Complex.normSq v-a)+(T*v).re+((H+2*c*v)*w^2-c*conj v*w^4).re

theorem elliptic_signed_parent_model (P : TaylorParent 2)
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (a : ℝ) (H c T k v w : ℂ) (hw : ‖w‖=1) (q : ℝ) :
    let b := -2*(v*conj w).re
    ellipticSignedParentQuotient P p a H c T k v w (b+q) =
      q^2+ellipticSignedBase a H c T v w+(ellipticParentChordError P p c T k v (w,q)).re := by
  intro b
  dsimp only [ellipticSignedParentQuotient,ellipticParentChordError,ellipticSignedBase,b]
  rw [elliptic_laurent_chord_real a H c T k v w hw q,Complex.add_re,elliptic_laurent_shift_real v hw,
    Complex.ofReal_add]
  ring

theorem elliptic_signed_parent_continuous (P : TaylorParent 2)
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (a : ℝ) (H c T k v w : ℂ)
    (hV : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0) :
    ContinuousAt (ellipticSignedParentQuotient P p a H c T k v w) 0 := by
  have hh : ContinuousAt (fun q : ℝ ↦ ellipticModelQuotient a H c T k v w q) 0 := by
    unfold ellipticModelQuotient; fun_prop
  exact hh.add hV.differentiableAt.hasDerivAt.real_of_complex.continuousAt

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
