import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePairRestore
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.CPolynomialDef

/-! # The four-degree perturbation of Taylor coefficients by the subtracted line square -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_finite_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ} (hp : HasFPowerSeriesAt f p 0) (x : E)
    (N : ℕ) (c : ℕ → ℂ) (hc : ∀ i : ℕ, (N ≤ i) → c i = 0)
    (he : ∀ s : ℂ, f (s • x) = ∑ i ∈ range N, c i*s^i) (i : ℕ) :
    p i (fun _ ↦ x)=c i := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  let q := FormalMultilinearSeries.ofScalars ℂ c
  have hq : HasFiniteFPowerSeriesOnBall (f ∘ L) q 0 N 1 := by
    apply HasFiniteFPowerSeriesOnBall.mk' (fun k hk ↦ FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
      (E:=ℂ) (hc k hk)) (by norm_num)
    intro z _
    rw [zero_add]
    change _ = f (z • x)
    rw [he z]
    apply sum_congr rfl
    intro k _
    exact FormalMultilinearSeries.ofScalars_apply_eq c z k
  have h₀ : HasFPowerSeriesAt f p (L 0) := by simpa using hp
  have h := (h₀.compContinuousLinearMap (u:=L)).eq_formalMultilinearSeries hq.hasFiniteFPowerSeriesAt.hasFPowerSeriesAt
  have hm := congrArg (fun q' : FormalMultilinearSeries ℂ ℂ ℂ ↦ q' i (fun _ ↦ (1:ℂ))) h
  change p i (fun _ ↦ (1:ℂ) • x)=(FormalMultilinearSeries.ofScalars ℂ c) i (fun _ ↦ 1) at hm
  simpa only [one_smul,FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one] using hm

def ellipticProjection (n : ℂ) (x : Fin 2 → ℝ) : ℝ := n.re*x 0+n.im*x 1

def ellipticLinePairCoefficients (t : ℝ) (n m v : ℂ) (x : Fin 2 → ℝ) : ℕ → ℝ :=
  let an := ellipticProjection n x
  let am := ellipticProjection m x
  let bn := n.re*v.re+n.im*v.im
  let bm := m.re*v.re+m.im*v.im
  let a := an*am
  let b := -(an*bm+am*bn)
  let c := bn*bm
  fun k ↦ match k with
    | 0 => t*c^2
    | 1 => 2*t*b*c
    | 2 => t*(b^2+2*a*c)
    | 3 => 2*t*a*b
    | 4 => t*a^2
    | _ => 0

theorem elliptic_linepair_directional {t : ℝ} {n m v : ℂ}
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt (ellipticLinePairSquare t n m v) p 0) (x : Fin 2 → ℝ) (k : ℕ) :
    directionalCoeff p (realSlice x) k = ellipticLinePairCoefficients t n m v x k := by
  let c := ellipticLinePairCoefficients t n m v x
  have hc : ∀ i : ℕ, (5 ≤ i) → (c i : ℂ) = 0 := by
    intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp [c,ellipticLinePairCoefficients,show ∀ j : ℕ, 5+j=j+5 by omega]
  have H := elliptic_finite_diagonal hp (realSlice x) 5 (fun j ↦ (c j:ℂ)) hc (fun s ↦ by
    simp only [sum_range_succ,sum_range_zero,zero_add]
    dsimp [c,ellipticLinePairCoefficients,ellipticLinePairSquare,ellipticAffineLine,ellipticProjection,
      realSlice,Pi.smul_apply,smul_eq_mul]
    push_cast; ring) k
  exact congrArg Complex.re H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
