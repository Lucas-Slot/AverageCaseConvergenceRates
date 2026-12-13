import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialStationaryGraph
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskReflection

/-! A holomorphic radial change on the original bidisk makes the elliptic
profile stationary on uv=a. On the real circle uniqueness selects a real
radial displacement. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRadialEval (P : ℂ × ℂ → ℂ) (z : (ℂ × ℂ) × ℂ) := P ((1+z.2) • z.1)

def ellipticPhysicalProfile (a c : ℝ) (P : ℂ × ℂ → ℂ) (z : ℂ × ℂ) :=
  (z.1*z.2-(a : ℂ))^2 + (c : ℂ) + P z

theorem ellipticRadialEval_analytic {P : ℂ × ℂ → ℂ} {x : ℂ × ℂ} {t : ℂ}
    (hP : AnalyticAt ℂ P ((1+t) • x)) : AnalyticAt ℂ (ellipticRadialEval P) (x,t) :=
  hP.comp (f := fun z : (ℂ × ℂ) × ℂ ↦ (1+z.2) • z.1) ((analyticAt_const.add analyticAt_snd).smul analyticAt_fst)

theorem ellipticPhysicalProfile_on_conic {x : ℂ × ℂ} {a : ℝ} (hx : x.1*x.2 = (a : ℂ))
    (c : ℝ) (P : ℂ × ℂ → ℂ) (t : ℂ) :
    ellipticPhysicalProfile a c P ((1+t) • x) = (a : ℂ)^2*((1+t)^2-1)^2 + ellipticRadialEval P (x,t)+c := by
  simp only [ellipticPhysicalProfile,ellipticRadialEval,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show (1+t)*x.1*((1+t)*x.2)=(1+t)^2*(x.1*x.2) by ring,hx]
  ring

private theorem unique_real_critical_point {f : ℂ → ℂ} {t : ℂ} (ht : ‖t‖ ≤ 1/4)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hn : NonnegativeDiameter f 1)
    (hc : HasDerivAt f 0 t) (hu : ∀ w : ℂ, ‖w‖ ≤ 1/4 → HasDerivAt f 0 w → w=t) : t.im = 0 := by
  have hw : conj t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [Complex.norm_conj]; linarith)
  have he : f =ᶠ[𝓝 (conj t)] diskReflect f := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz using (diskReflect_eq zero_lt_one hf hn hz).symm
  have hd : HasDerivAt (diskReflect f) 0 (conj t) := by
    change HasDerivAt (fun z : ℂ ↦ conj (f (conj z))) 0 (conj t)
    simpa only [Function.comp_def,map_zero] using hc.conj_conj
  exact Complex.conj_eq_iff_im.mp (hu (conj t) (by simpa using ht) (hd.congr_of_eventuallyEq he))

private theorem frozen_radial_real {P : ℂ × ℂ → ℂ} {x : ℂ × ℂ} {a V : ℝ} {g : ℂ} (hg : ‖g‖ ≤ 1/4)
    (he : ∀ t : ℂ, ‖t‖ ≤ 1 → AnalyticAt ℂ (ellipticRadialEval P) (x,t) ∧ ‖ellipticRadialEval P (x,t)‖ ≤ V)
    (hz : ellipticRadialDenominator a g*g + ellipticFiberDerivative (ellipticRadialEval P) (x,g) = 0)
    (hu : ∀ t : ℂ, ‖t‖ ≤ 1/4 → ellipticRadialDenominator a t*t + ellipticFiberDerivative (ellipticRadialEval P) (x,t) = 0 → t=g)
    (hr : ∀ t : ℝ, |t| < 1 → (ellipticRadialEval P (x,t)).im = 0) : g.im = 0 := by
  let f (t : ℂ) := (a : ℂ)^2*((1+t)^2-1)^2 + ellipticRadialEval P (x,t) + V
  have hd (t : ℂ) (ht : ‖t‖ ≤ 1) : HasDerivAt f
      (ellipticRadialDenominator a t*t + ellipticFiberDerivative (ellipticRadialEval P) (x,t)) t :=
    (elliptic_radial_curve_deriv a (he t ht).1).add_const _
  have hf : AnalyticOnNhd ℂ f (ball 0 1) := DifferentiableOn.analyticOnNhd
    (fun t ht ↦ (hd t (mem_ball_zero_iff.mp ht).le).differentiableAt.differentiableWithinAt) isOpen_ball
  apply unique_real_critical_point hg hf _ (by simpa only [hz] using hd g (hg.trans (by norm_num)))
    (fun t ht h ↦ hu t ht ((hd t (ht.trans (by norm_num))).unique h))
  intro t ht
  have ht' : |t| < 1 := by simpa [mem_ball_zero_iff,Real.norm_eq_abs] using ht
  have hn := (he (t : ℂ) (mem_ball_zero_iff.mp ht).le).2
  have hRe := (Complex.abs_re_le_norm (ellipticRadialEval P (x,t))).trans hn
  have hb : (a : ℂ)^2*((1+(t:ℂ))^2-1)^2 = ((a^2*((1+t)^2-1)^2 : ℝ) : ℂ) := by push_cast; rfl
  change 0 ≤ (a:ℂ)^2*((1+(t:ℂ))^2-1)^2 + ellipticRadialEval P (x,t) + V
  rw [hb,Complex.nonneg_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,hr t ht',add_zero]
  exact ⟨by linarith only [(abs_le.mp hRe).1, mul_nonneg (sq_nonneg a) (sq_nonneg ((1+t)^2-1))], trivial⟩

theorem elliptic_radial_straightening {L a V : ℝ} (hL : 0 < L) (ha : 0 < a) (hsmall : V/a^2 ≤ 1/16)
    (c : ℝ) (P : ℂ × ℂ → ℂ) (hf : AnalyticOnNhd ℂ P (ball 0 (2*L)))
    (hb : ∀ z ∈ ball (0 : ℂ × ℂ) (2*L), ‖P z‖ ≤ V) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 L) ∧ ∀ x ∈ ball (0 : ℂ × ℂ) L,
      ‖G x‖ ≤ V/a^2 ∧ ellipticRadialDenominator a (G x)*G x + ellipticFiberDerivative (ellipticRadialEval P) (x,G x) = 0 ∧
      ((∀ t : ℝ, |t| < 1 → (ellipticRadialEval P (x,t)).im = 0) → (G x).im = 0) ∧
      (x.1*x.2 = (a : ℂ) →
        let f := fun t : ℂ ↦ ellipticPhysicalProfile a c P ((1+t) • x)
        HasDerivAt f 0 (G x) ∧ (NonnegativeDiameter f 1 → (G x).im = 0)) := by
  have hinc (x : ℂ × ℂ) (hx : x ∈ ball 0 L) (t : ℂ) (ht : ‖t‖ ≤ 1) : (1+t) • x ∈ ball 0 (2*L) := by
    have H := norm_add_le (1 : ℂ) t
    rw [norm_one] at H
    rw [mem_ball_zero_iff,norm_smul]
    exact (mul_le_mul_of_nonneg_right (by linarith only [H,ht] : ‖1+t‖ ≤ 2) (norm_nonneg x)).trans_lt
      (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (by norm_num))
  have he (x : ℂ × ℂ) (hx : x ∈ ball 0 L) (t : ℂ) (ht : ‖t‖ ≤ 1) :=
    And.intro (ellipticRadialEval_analytic (hf _ (hinc x hx t ht))) (hb _ (hinc x hx t ht))
  obtain ⟨G,hG⟩ := elliptic_radial_stationary_graph isOpen_ball ha hsmall (e := ellipticRadialEval P) he
  refine ⟨G,fun x hx ↦ (hG x hx).1,?_⟩
  intro x hx
  obtain ⟨_,hG₀,hzero,_,huniq⟩ := hG x hx
  have hqtr : ‖G x‖ ≤ 1/4 := hG₀.trans (hsmall.trans (by norm_num))
  refine ⟨hG₀,hzero,frozen_radial_real hqtr (he x hx) hzero huniq,?_⟩
  intro hxy f
  have hd (w : ℂ) (hw : ‖w‖ ≤ 1) : HasDerivAt f
      (ellipticRadialDenominator a w*w+ellipticFiberDerivative (ellipticRadialEval P) (x,w)) w := by
    have H := (elliptic_radial_curve_deriv a (he x hx w hw).1).add_const (c : ℂ)
    exact H.congr_of_eventuallyEq (Eventually.of_forall (fun t ↦ ellipticPhysicalProfile_on_conic hxy c P t))
  have hstat : HasDerivAt f 0 (G x) := hzero ▸ hd _ (hqtr.trans (by norm_num))
  refine ⟨hstat,fun hn ↦ unique_real_critical_point hqtr ?_ hn hstat ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    exact (hd w (mem_ball_zero_iff.mp hw).le).differentiableAt.differentiableWithinAt
  · intro w hw h
    exact huniq w hw ((hd w (hw.trans (by norm_num))).unique h)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
