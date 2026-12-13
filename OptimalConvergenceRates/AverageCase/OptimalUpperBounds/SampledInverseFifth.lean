import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltInverseOrder

/-! A uniform fifth-order bound for the inverse used by any stopped
witness, in terms of its physical frame. The witness need not have
been chosen by a particular construction. -/

noncomputable section

open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def flagInverseFifthConstant (n : ℕ) (K : ℝ) : ℝ := (2*(n:ℝ)*((n:ℝ)*K)^2)^2*8^5

theorem exact_flag_inverse_fifth_germ {h d : ℕ} (hd : 2 ≤ d) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R)
    {p : Fin (3+h) → ℝ} {T : ChartFrame (3+h)} (hT : ∀ i j, |T (Pi.single j 1) i| ≤ K)
    {I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ)} (hI : ExactFlagInverse d p T R I) :
    ∀ᶠ z in 𝓝 0, ‖I z-z‖ ≤ flagInverseFifthConstant (3+h) K*‖z‖^5 := by
  let n := 3+h
  let B := (n:ℝ)*K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let s := univ.map (softFlagEmbedding h)
  have hc : Continuous (fun z : Fin n → ℂ ↦ (n:ℝ)*B^2*(8*‖z‖)^2) := by fun_prop
  have hsmall := (hc.continuousAt (x := 0)).tendsto.eventually_lt_const
    (show (n:ℝ)*B^2*(8*‖(0 : Fin n → ℂ)‖)^2 < 1/4 by norm_num)
  filter_upwards [hsmall,ball_mem_nhds (0 : Fin n → ℂ) hR] with z hsmall hz
  obtain ⟨hb,he,_⟩ := hI z hz
  have hj : (n:ℝ)*B^2*‖I z‖^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)).trans hsmall.le
  have H := tiltError_fifth_bound hd s p (complexFrame T) hB (complexFrame_bound T hT hK (I z)) hj
  have he' : I z-z = -tiltError d s p (complexFrame T) (I z) := by
    change I z+tiltError d s p (complexFrame T) (I z)=z at he
    linear_combination he
  rw [he',norm_neg]
  exact H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 5) (sq_nonneg _)).trans_eq
    (by change (2*(n:ℝ)*B^2)^2*(8*‖z‖)^5=(2*(n:ℝ)*B^2)^2*8^5*‖z‖^5; ring))

theorem sampled_inverse_fifth_germ {h d : ℕ} (hd : 2 ≤ d)
    {a δ c B R t H J M Q V K : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V) (hR : 0 < R) (hK : 0 ≤ K)
    (hT : ∀ i j, |((coordinateFlagFrame (sampledBlockFrame a δ ha.ne' hδ.ne' S.N)).trans U) (Pi.single j 1) i| ≤ K) :
    let G (z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) := (packFlagProduct h).symm (S.I (packFlagProduct h z))
    AnalyticAt ℂ G 0 ∧ G 0=0 ∧ ∀ᶠ z in 𝓝 0, ‖G z-z‖ ≤ flagInverseFifthConstant (3+h) K*‖z‖^5 := by
  intro G
  let L := packFlagProduct h
  have h₀ : S.I 0=0 := by
    apply norm_le_zero_iff.mp
    simpa only [norm_zero,mul_zero] using (S.inverse 0 (mem_ball_self hR)).1
  have hI : AnalyticAt ℂ S.I (L 0) := by rw [map_zero]; exact S.inverse_analytic _ (mem_ball_self hR)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (L.continuousAt (x := 0)).tendsto
  refine ⟨(L.symm.analyticAt _).comp (hI.comp (L.analyticAt _)),by simp [G,h₀],?_⟩
  filter_upwards [hL.eventually (exact_flag_inverse_fifth_germ hd hK hR hT S.inverse)] with z hz
  have he : ‖G z-z‖=‖S.I (L z)-L z‖ := by
    rw [←norm_packFlagProduct (G z-z),map_sub]
    change ‖L (L.symm _)-L z‖=_
    rw [L.apply_symm_apply]
  rw [he]
  simpa only [L,norm_packFlagProduct] using hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
