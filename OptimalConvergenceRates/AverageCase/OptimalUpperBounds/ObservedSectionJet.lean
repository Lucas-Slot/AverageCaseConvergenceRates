import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RawPhysicalObjective
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Measurable Taylor observations of a sampled section

Successive real difference quotients define the observations for every input form.
On each open patch where the measured values agree with a smooth section, the
observations are exactly its multilinear derivatives, in arbitrary fixed directions. -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def observedRow (f : (Fin 2 → ℝ) → ℝ) (u x : Fin 2 → ℝ) : ℝ :=
  limsup (fun n ↦ (step n)⁻¹ * (f (x + step n • u) - f x)) atTop

private theorem observedRow_eq {f : (Fin 2 → ℝ) → ℝ} {a : ℝ} {u x : Fin 2 → ℝ}
    (hf : HasLineDerivAt ℝ f a x u) : observedRow f u x = a := by
  have ht : Tendsto step atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  exact (hf.tendsto_slope_zero_right.comp ht).limsup_eq

/-- Order-zero observation is the physical value. Each successor adds one real direction. -/
def observedJet (f : (Fin 2 → ℝ) → ℝ) : (k : ℕ) → (Fin k → Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ
  | 0, _, x => f x
  | k + 1, v, x => observedRow (observedJet f k (Fin.tail v)) (v 0) x

theorem measurable_observedJet {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → (Fin 2 → ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
    (k : ℕ) (v : Fin k → Fin 2 → ℝ) :
    Measurable fun z : Ω × (Fin 2 → ℝ) ↦ observedJet (f z.1) k v z.2 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    apply Measurable.limsup
    intro n
    have hg := ih (Fin.tail v)
    exact measurable_const.mul ((hg.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub hg)

theorem observedJet_eq {f g : (Fin 2 → ℝ) → ℝ} {s : Set (Fin 2 → ℝ)}
    (hs : IsOpen s) (hfg : EqOn f g s) (hg : ContDiffOn ℝ ⊤ g s)
    (k : ℕ) (v : Fin k → Fin 2 → ℝ) (x : Fin 2 → ℝ) (hx : x ∈ s) :
    observedJet f k v x = iteratedFDeriv ℝ k g x v := by
  induction k generalizing x with
  | zero => simpa [observedJet, iteratedFDeriv_zero_apply] using hfg hx
  | succ k ih =>
    have hd := ((hg x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := k) (by simp)
    rw [hd.iteratedFDeriv_succ_apply_left']
    apply observedRow_eq
    have hline := (hd.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt.hasLineDerivAt (v 0)
    apply hline.congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact ih (Fin.tail v) y hy

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
