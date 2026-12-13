import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerConservation
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation of normally summable families of bidisk
series with summable Wiener gradients. -/

noncomputable section
open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def bidiskCovector : (ℂ × ℂ) →L[ℂ] ((ℂ × ℂ) →L[ℂ] ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (ContinuousLinearMap.fst ℂ ℂ ℂ) +
  (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem wienerEval_tsum {ι : Type*} {F : ι → BidiskWiener} (hF : Summable F)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) : wienerEval (∑' i, F i) z = ∑' i, wienerEval (F i) z :=
  (wienerCharacter z hz).map_tsum hF

theorem HasWienerGradient.tsum {ι : Type*} {F : ι → BidiskWiener} {G : ι → WienerPair}
    (hF : Summable F) (hG : Summable (fun i ↦ ‖G i‖))
    (hgrad : ∀ i, HasWienerGradient (wienerEval (F i)) (G i)) :
    HasWienerGradient (wienerEval (∑' i, F i)) (∑' i, G i) := by
  intro z hz
  let d (i : ι) (x : ℂ × ℂ) := wienerEval (G i).1 x • ContinuousLinearMap.fst ℂ ℂ ℂ +
    wienerEval (G i).2 x • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hd (i : ι) (x : ℂ × ℂ) (hx : x ∈ ball 0 1) : ‖d i x‖ ≤ ‖bidiskCovector‖*‖G i‖ := by
    have hh := (mem_ball_zero_iff.mp hx).le
    have he : d i x = bidiskCovector (pairCharacter x hh (G i)) := rfl
    rw [he]
    exact (bidiskCovector.le_opNorm _).trans (mul_le_mul_of_nonneg_left (pairCharacter_norm hh (G i)) (norm_nonneg _))
  have h₀ : Summable (fun i ↦ wienerEval (F i) 0) := (wienerCharacter 0 (by simp)).summable hF
  have hb : (0 : ℂ × ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hh := hasFDerivAt_tsum_of_isPreconnected (hG.mul_left ‖bidiskCovector‖) isOpen_ball
    (convex_ball (0:ℂ × ℂ) (1:ℝ)).isPreconnected (fun i x hx ↦ hgrad i x (mem_ball_zero_iff.mp hx))
    hd hb h₀ (mem_ball_zero_iff.mpr hz)
  let L := (bidiskCovector.restrictScalars ℝ).comp (pairCharacter z hz.le)
  have he : L (∑' i, G i)=∑' i, d i z := L.map_tsum hG.of_norm
  change HasFDerivAt _ (L (∑' i, G i)) z
  rw [he]
  apply hh.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx
  exact wienerEval_tsum hF (mem_ball_zero_iff.mp hx).le

def monomialGradient (i : ℕ × ℕ) (c : ℝ) : WienerPair :=
  ((c*i.1) • seriesMonomial (i.1-1,i.2),(c*i.2) • seriesMonomial (i.1,i.2-1))

theorem monomialGradient_norm (i : ℕ × ℕ) (c : ℝ) : ‖monomialGradient i c‖ ≤ ‖c‖*(i.1+i.2 : ℝ) := by
  simp only [monomialGradient,Prod.norm_def,norm_smul,norm_mul,norm_seriesMonomial,mul_one,
    Real.norm_natCast,max_le_iff]
  constructor <;> nlinarith [norm_nonneg c,show 0 ≤ (i.1:ℝ) by positivity,show 0 ≤ (i.2:ℝ) by positivity,
    mul_nonneg (norm_nonneg c) (Nat.cast_nonneg i.1 : 0 ≤ (i.1:ℝ)),mul_nonneg (norm_nonneg c) (Nat.cast_nonneg i.2 : 0 ≤ (i.2:ℝ))]

theorem wiener_monomial_gradient (i : ℕ × ℕ) (c : ℝ) :
    HasWienerGradient (wienerEval (c • seriesMonomial i)) (monomialGradient i c) := by
  intro z hz
  have hh := ((((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := z)).pow i.1).mul
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := z)).pow i.2)).const_mul (c:ℂ)
  change HasFDerivAt (fun v : ℂ × ℂ ↦ (c:ℂ)*(v.1^i.1*v.2^i.2)) _ z at hh
  have he (j : ℕ × ℕ) (a : ℝ) {v : ℂ × ℂ} (hv : ‖v‖ ≤ 1) :
      wienerEval (a • seriesMonomial j) v = (a:ℂ)*(v.1^j.1*v.2^j.2) := by
    rw [← wienerCharacter_eval _ hv,map_smul]
    simp [wienerCharacter,bidiskMonomial,Complex.real_smul]
  have hlocal : wienerEval (c • seriesMonomial i) =ᶠ[𝓝 z] (fun v : ℂ × ℂ ↦ (c:ℂ)*(v.1^i.1*v.2^i.2)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with x hx
    exact he _ _ (mem_ball_zero_iff.mp hx).le
  convert hh.congr_of_eventuallyEq hlocal using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [monomialGradient,he _ _ hz.le]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
