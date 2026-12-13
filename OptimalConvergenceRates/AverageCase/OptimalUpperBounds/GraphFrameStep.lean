import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ComplexGraphTangent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardAxisTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealTiltInverse

/-! The coordinates of a true stationary graph in the transported flag.
The last coordinate is exactly the nonlinear error after subtracting the
graph tangent, while the remaining coordinates are inherited. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReductionLink.graphFrame_real {n : ℕ} {P : StoppingInput (n+1)} {U : StoppingInput n}
    (l : ReductionLink P U) (x v : Fin n → ℝ) (W : RealFrame n) :
    let β := splitFrameScale n
    let y := x+W v
    let h := linkGraph l y-(linkGraph l x+fderiv ℝ (linkGraph l) x (W v))
    l.liftPoint x+l.liftFrame x W (β • packHardFirst n (h,v))=l.liftPoint y := by
  intro β y h
  let Q := realRotationFrame l.rotation
  let Z (z : Fin n → ℝ) := packHardFirst n (linkGraph l z,z)
  have he (z : Fin n → ℝ) : l.liftPoint z=β • Q (Z z) := rfl
  rw [map_smul,he,he,← smul_add,show l.liftFrame x W (packHardFirst n (h,v))=
    Q (packHardFirst n (h+fderiv ℝ (linkGraph l) x (W v),W v)) from extendedFlagFrame_pack ..,← map_add]
  apply congrArg (β • ·)
  apply congrArg Q
  change packHardFirst n (linkGraph l x,x)+packHardFirst n (h+_,W v)=packHardFirst n (linkGraph l y,y)
  rw [← map_add]
  apply congrArg (packHardFirst n)
  ext1
  · change linkGraph l x+(h+_)=_
    dsimp only [h]; abel
  · rfl

def ReductionLink.graphFrameError {n : ℕ} {P : StoppingInput (n+1)} {U : StoppingInput n}
    (l : ReductionLink P U) (x : Fin n → ℝ) (w : Fin n → ℂ) :=
  l.complexGraph (realSlice x+w)-(l.complexGraph (realSlice x)+fderiv ℂ l.complexGraph (realSlice x) w)

theorem ReductionLink.graphFrameError_real {n : ℕ} {P : StoppingInput (n+1)} {U : StoppingInput n}
    (l : ReductionLink P U) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x v : Fin n → ℝ} (hx : ‖x‖ < l.S*l.ρ) (hy : ‖x+v‖ < l.S*l.ρ) :
    l.graphFrameError x (realSlice v)=((linkGraph l (x+v)-(linkGraph l x+fderiv ℝ (linkGraph l) x v):ℝ):ℂ) := by
  have he : realSlice x+realSlice v=realSlice (x+v) := by ext i; simp [realSlice]
  rw [graphFrameError,he,l.complexGraph_real hl hc hx,l.complexGraph_real hl hc hy,l.complexGraph_tangent hl hc hx]
  push_cast
  rfl

theorem ReductionLink.graphFrameError_analytic {n : ℕ} {P : StoppingInput (n+1)} {U : StoppingInput n}
    (l : ReductionLink P U) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} {w : Fin n → ℂ} (hy : ‖realSlice x+w‖ < l.S*l.ρ) :
    AnalyticAt ℂ (l.graphFrameError x) w :=
  ((l.complexGraph_spec hl hc hy).1.comp (analyticAt_const.add analyticAt_id)).sub
    (analyticAt_const.add ((fderiv ℂ l.complexGraph (realSlice x)).analyticAt w))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
