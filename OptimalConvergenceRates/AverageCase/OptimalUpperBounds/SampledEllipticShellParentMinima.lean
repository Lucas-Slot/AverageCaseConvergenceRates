import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentReality
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentStationary

/-! # The real global signed minimum on each parent chord -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_real_minima (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (c T k v : ℂ) {R τ D : ℝ} (hR : 0<R) (hR₁ : R≤1) (hτ : 0≤τ) (hτR : τ≤R^2)
    (hD : 0≤D) (hsmall : ellipticChordErrorConstant D^2*τ≤1)
    (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) :
    let E := ellipticParentChordError P p c T k v
    let C := ellipticChordErrorConstant D
    ∃ V : ℂ → ℂ, ∃ g : ℂ → ℝ,
      (∀ w ∈ ellipticChordAnnulus, AnalyticAt ℂ V w ∧ ‖V w‖≤(C+3*C^2)*τ*R^2) ∧
      ∀ w : ℂ, ‖w‖=1 → |g w|≤R ∧
        (V w).re=(g w)^2+(E (w,g w)).re ∧
        ∀ q : ℝ, |q|≤8*R → (g w)^2+(E (w,g w)).re≤q^2+(E (w,q)).re := by
  intro E C
  have hτ₁ := hτR.trans (pow_le_one₀ hR.le hR₁)
  have hCR : C*τ≤R := by
    change C^2*τ≤1 at hsmall
    have hh := mul_le_mul_of_nonneg_right hsmall hτ
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) hR.le
    nlinarith only [hh,hτR]
  obtain ⟨G,V,H⟩ := elliptic_parent_stationary_chord P hp c T k v hR hR₁ hτ hτR hD hsmall
    hv hc hT hk hL hK h₅
  obtain ⟨hB,_⟩ := elliptic_parent_laurent_error P hp c T k v hR hR₁ hτ hτ₁ hD hv hc hT hk hL hK h₅
  refine ⟨V,fun w ↦ (G w).re,fun w hw ↦ ⟨(H w hw).2.2.2.2.2.1,(H w hw).2.2.2.2.1⟩,?_⟩
  intro w hw
  have hW : w∈ellipticChordAnnulus :=
    ⟨norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero),by linarith only [hw],by rw [norm_inv,hw]; norm_num⟩
  obtain ⟨hg,_,_,hV,_,_,huniq⟩ := H w hW
  obtain ⟨hre,hmin⟩ := elliptic_critical_graph_is_minimum E w (G w) (by positivity : 0<8*R)
    (by change 4*(C*τ*R)≤(8*R)^2; nlinarith only [mul_le_mul_of_nonneg_right hCR hR.le,sq_nonneg R])
    (fun q hq ↦ hB w hW q (mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hq).trans (by linarith))))
    (elliptic_centered_error_real P hp c T k v w hR hv hw hL (mul_nonneg hD hτ) h₅) huniq
  refine ⟨(Complex.abs_re_le_norm _).trans (hg.trans (by linarith only [hCR,hR])),?_,hmin⟩
  rw [hV, ←hre]
  simp only [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
