import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellFixedQuotient

/-! # The uniform comparison on the larger real disk for the actual sampled parent -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticFixedChordConstant (b D : ℝ) : ℝ :=
  D*(1+8*b+11*b^2)+4*(1458*D*(129*b)^5+D*(129*b)^6)/(2*b)^2

theorem elliptic_parent_fixed_chord (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {b τ D : ℝ} (hb : 1≤b) (hτ : 0≤τ) (hτ₁ : τ≤1) (hD : 0≤D)
    (hv : ‖v‖≤b) (hH : ‖H‖≤D*τ) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : 129*b≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ w : ℂ, ‖w‖=1 → IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0)
    (w : ℂ) (hw : ‖w‖=1) (q : ℝ) (hq : |q|≤b) :
    q^2*((q+2*(v*conj w).re)^2+2*(Complex.normSq v-a)-ellipticFixedChordConstant b D*τ)≤
      ellipticParentValue P (v+(q:ℂ)*w)-ellipticParentValue P v := by
  have hb₀ := zero_lt_one.trans_le hb
  have hP : ‖v‖+64*(2*b)≤129*b := by linarith
  have hK₀ := mul_nonneg (by norm_num : (0:ℝ)≤2) P.bound_nonneg
  have hd : 0≤2*P.K/(P.L:ℝ)^2 := div_nonneg hK₀ (sq_nonneg _)
  have hn : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  have htail := (elliptic_parent_laurent_tail P hp v (by positivity : 0<2*b) (hP.trans hL)
    (mul_nonneg hD hτ) h₅).2 w hn (by linarith only [hw]) (by rw [norm_inv,hw]; norm_num)
  have hz := (htail 0 (mem_ball_self (by positivity))).1
  have hA : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0 :=
    hz.comp (analyticAt_const.prod analyticAt_id)
  rw [elliptic_centered_parent_chord P p d a l H c T k v w hw hjet (hmin w hw) hA q]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hy : (q:ℂ)∈ball 0 (2*b) := mem_ball_zero_iff.mpr (by
    simp only [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hq,hb₀])
  have HH := (htail q hy).2
  change ‖ellipticParentLaurentTail P p v (w,q)‖≤_ at HH
  have hK' : 2*P.K/(P.L:ℝ)^2≤D*τ := hK.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_le_mul_of_nonneg_left hτ₁ hτ]) hD)
  have hB : ‖ellipticParentLaurentTail P p v (w,q)‖≤
      4*(1458*(D*τ)*(129*b)^5+(D*τ)*(129*b)^6)/(2*b)^2 := HH.trans (by gcongr)
  have hm := elliptic_model_quotient_fixed a H c T k v w hb (mul_nonneg hD hτ) hv hw hq hH hc hT hk
  have h₀ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hB)).1
  dsimp only [ellipticFixedChordConstant]
  linear_combination (abs_le.mp hm).1 + h₀

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
