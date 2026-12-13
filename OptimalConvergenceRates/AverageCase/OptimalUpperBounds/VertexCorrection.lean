import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingMixedCubic
import Mathlib.Topology.MetricSpace.Contracting

/-! The two vertex equations form a small Lipschitz perturbation of an
invertible affine map. The original upper bounds on the correction and on
changes of the selected angle suffice to obtain an exact vertex. -/

noncomputable section
open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem correct_vertex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : V ≃ₗ[ℝ] V) (F : V → V) {x₀ : V} {ε I δ : ℝ} (hε : 0 ≤ ε) (hI : 0 ≤ I)
    (hinv : ∀ w, ‖L.symm w‖ ≤ I*‖w‖) (hsmall : I*δ ≤ 1/2) (hinit : ‖L.symm (F x₀)‖ ≤ ε/2)
    (herror : ∀ x ∈ closedBall x₀ ε, ∀ y ∈ closedBall x₀ ε,
      ‖F x-F y-L (x-y)‖ ≤ δ*‖x-y‖) :
    ∃ x ∈ closedBall x₀ ε, F x=0 ∧ ∀ y ∈ closedBall x₀ ε, F y=0 → y=x := by
  let G (x : V) := x-L.symm (F x)
  let D := closedBall x₀ ε
  have hx₀ : x₀ ∈ D := mem_closedBall_self hε
  have hlip : LipschitzOnWith (1/2 : NNReal) G D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    have he : G x-G y = -L.symm (F x-F y-L (x-y)) := by simp [G]; abel
    rw [he,norm_neg]
    apply (hinv _).trans
    have h := mul_le_mul_of_nonneg_left (herror x hx y hy) hI
    have h' := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y))
    change _ ≤ (1/2:ℝ)*‖x-y‖
    linarith
  have hin : MapsTo G D D := by
    intro x hx
    apply mem_closedBall.mpr
    apply (dist_triangle _ (G x₀) _).trans
    have h := hlip.dist_le_mul x hx x₀ hx₀
    have hd : dist (G x₀) x₀ = ‖L.symm (F x₀)‖ := by rw [dist_eq_norm]; simp [G]
    rw [hd]
    change dist (G x) (G x₀) ≤ (1/2:ℝ)*dist x x₀ at h
    linarith only [h,mem_closedBall.mp hx,hinit]
  have hcontract : ContractingWith (1/2 : NNReal) (hin.restrict G D D) :=
    ⟨by norm_num,fun x y ↦ hlip x.property y.property⟩
  obtain ⟨x,hx,hxG,_⟩ := hcontract.exists_fixedPoint' (f := G) isClosed_closedBall.isComplete hin hx₀ (edist_ne_top _ _)
  have he (v : V) : G v=v ↔ F v=0 := by
    change v-L.symm (F v)=v ↔ F v=0
    simp
  refine ⟨x,hx,(he x).mp hxG,?_⟩
  intro y hy hyF
  have h := hlip.dist_le_mul y hy x hx
  rw [(he y).mpr hyF,(show G x=x from hxG)] at h
  change dist y x ≤ (1/2:ℝ)*dist y x at h
  exact dist_eq_zero.mp (le_antisymm (by linarith only [h]) dist_nonneg)

theorem mixed_vertex_row_error {V : Type*} [NormedAddCommGroup V] (U : Set V)
    (q : V → Fin 5 → ℝ) (b : V → Fin 4 → ℝ) (L : V → ℝ) {c r m s h₃ h₄ ζ : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hr₁ : r ≤ 1) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hb : ∀ x ∈ U, ‖b x‖ ≤ m)
    (hc₃ : ∀ x ∈ U, ∀ y ∈ U, ‖b x-b y‖ ≤ h₃*‖x-y‖)
    (hc₄ : ∀ x ∈ U, ∀ y ∈ U, ‖q x-q y‖ ≤ h₄*‖x-y‖)
    (hchart : ∀ x ∈ U, AngularChart c r (q x)) (hslot : ∀ x ∈ U, |q x 1| ≤ c*s)
    (hlin : ∀ x ∈ U, ∀ y ∈ U, |b x 1-b y 1-L (x-y)| ≤ ζ*‖x-y‖) :
    let a (x : V) := selectedAngularSlope c r (q x)
    ∀ x ∈ U, ∀ y ∈ U, |mixedCubicAtSlope (b x) (a x)-mixedCubicAtSlope (b y) (a y)-L (x-y)| ≤
      (ζ+15*h₃*s+45*m*(20/c)*h₄)*‖x-y‖ := by
  intro a x hx y hy
  have hx' := selectedAngularSlope_spec hr hc (hchart x hx)
  have hy' := selectedAngularSlope_spec hr hc (hchart y hy)
  have hax : |a x| ≤ s := le_of_mul_le_mul_left (hx'.2.2.1.trans (hslot x hx)) hc
  have hd := selectedAngularSlope_lipschitz hr hr₁ hc (hchart y hy) (hchart x hx)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (hc₄ x hx y hy) (by positivity))
  have HH := mixedCubicTilt_lipschitz (b y) (b x) ((abs_le.mpr hy'.1).trans hr₁) ((abs_le.mpr hx'.1).trans hr₁)
  have H₁ := mul_le_mul (hc₃ x hx y hy) hax (abs_nonneg _) ((norm_nonneg _).trans (hc₃ x hx y hy))
  have H₂ := mul_le_mul (hb y hy) hd' (abs_nonneg _) hm
  rw [show mixedCubicAtSlope (b x) (a x)-mixedCubicAtSlope (b y) (a y)-L (x-y) =
    (b x 1-b y 1-L (x-y))+(mixedCubicTilt (b x) (a x)-mixedCubicTilt (b y) (a y)) by unfold mixedCubicAtSlope; ring]
  apply (abs_add_le ..).trans
  change |mixedCubicTilt (b x) (a x)-mixedCubicTilt (b y) (a y)| ≤ _ at HH
  nlinarith only [hlin x hx y hy,HH,H₁,H₂]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
