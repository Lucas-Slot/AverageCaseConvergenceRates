import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordConstant
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordAngularTube
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChord

/-! # The second and fourth harmonic windows after the projective angular estimate -/

noncomputable section
open Set Metric Complex Filter Topology
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_homogeneous_model_scale (a r : ℝ) (c k z : ℂ) :
    ellipticHomogeneousChordModel a c k ((r:ℂ)*z)=r^4*ellipticHomogeneousChordModel a c k z := by
  have H (d : ℂ) (j : ℕ) : (d*((r:ℂ)*z)^j).re=r^j*(d*z^j).re := by
    have e : d*((r:ℂ)*z)^j=((r^j:ℝ):ℂ)*(d*z^j) := by push_cast; rw [mul_pow]; ring
    rw [e]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h₄ : |r|^4=r^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
  simp only [ellipticHomogeneousChordModel]
  rw [H c 2,H k 4]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,h₄,sq_abs]
  ring

/-- A single holomorphic error on the unit annulus controls both angular
windows, including the trace-free quadratic and the cubic times the well radius. -/
theorem elliptic_rejected_laurent_coefficients {f F : ℂ → ℝ} {D : Set ℂ} {v c H : ℂ}
    {a t R M : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hM : 0 ≤ M) (V : ℂ → ℂ)
    (hpos : ∀ z, 0 ≤ F z) (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (hin : ∀ z ∈ D, ‖z-v‖ ≤ R → F (z-v) ≤ ‖z-v‖^2*(f z-f v))
    (hout : ∀ z ∈ D, R ≤ ‖z-v‖ → t*‖z-v‖^4 ≤ f z-f v)
    (hV : ∀ z : ℂ, z≠0 → ‖z‖<64 → ‖z⁻¹‖<64 → AnalyticAt ℂ V z ∧ ‖V z‖≤M)
    (he : ∀ z : ℂ, ‖z‖=1 → F z=ellipticHomogeneousChordModel a (H+2*c*v) (-c*conj v) z+(V z).re)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ D,
      t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ f z-f v) :
    let W := max (3010560000*M) (48*t*R^2)
    (‖c‖*‖v‖ ≤ W ∧ ‖H‖ ≤ 3*W) ∧ |a|≤2*W+M+t*R^2 := by
  let c₂ := H+2*c*v
  let c₄ := -c*conj v
  let A (z : ℂ) := F z-ellipticHomogeneousChordModel a c₂ c₄ z
  have ha (r : ℝ) (z : ℂ) : A ((r:ℂ)*z)=r^4*A z := by
    dsimp only [A]
    rw [hhom,elliptic_homogeneous_model_scale]; ring
  have hae (z : ℂ) (hz : ‖z‖=1) : A z=(V z).re := by
    dsimp only [A,c₂,c₄]; rw [he z hz]; abel
  have hb (z : ℂ) : |A z| ≤ M*‖z‖^4 := by
    by_cases hz : z=0
    · subst z
      have hz : A 0=0 := by simpa using ha 0 0
      simp [hz]
    have hn := norm_pos_iff.mpr hz
    let w := z/(‖z‖:ℂ)
    have hw : ‖w‖=1 := by simp [w,norm_div,abs_of_nonneg (norm_nonneg z),hn.ne']
    have hw' : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
    have hVw := (hV w hw' (by linarith only [hw]) (by rw [norm_inv,hw]; norm_num)).2
    have hs : (‖z‖:ℂ)*w=z := by dsimp [w]; field_simp [hn.ne']
    rw [←hs,ha,hae _ hw,hs,abs_mul,abs_of_nonneg (pow_nonneg hn.le _),mul_comm M]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hVw) (pow_nonneg hn.le _)
  have hcauchy (u : ℂ) (hu : ‖u‖=1) := elliptic_projective_angular_error A V hM ha hV hae hu
  have hs := elliptic_rejected_chord_amplitudes c₂ c₄ ht hR (by norm_num : (0:ℝ)<1/4) hpos hhom
    hin hout hb (fun u hu ↦ by
      obtain ⟨G,hG,hbound,hid⟩ := hcauchy u hu
      refine ⟨G,hG,hbound,fun x _ ↦ Filter.Eventually.of_forall fun y ↦ ?_⟩
      have hh := hid y
      dsimp only [A] at hh
      linarith only [hh]) hfail
  have hh : max ‖c₂‖ ‖c₄‖ ≤ max (3010560000*M) (48*t*R^2) := by
    have heq : 24*(490000*M)/(1/4:ℝ)^4=3010560000*M := by ring
    rw [heq] at hs
    exact hs.trans (max_le ((by linarith only [hM] : 4*M ≤ 3010560000*M).trans (le_max_left ..)) le_rfl)
  have h₂ := (le_max_left ‖c₂‖ ‖c₄‖).trans hh
  have h₄ := (le_max_right ‖c₂‖ ‖c₄‖).trans hh
  refine ⟨elliptic_signed_chord_windows h₂ h₄,?_⟩
  exact elliptic_rejected_chord_constant ht hR h₂ h₄ (hpos 1) hin hout hb hfail

theorem elliptic_rejected_laurent_windows {f F : ℂ → ℝ} {D : Set ℂ} {v c H : ℂ}
    {a t R M : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) (hM : 0 ≤ M) (V : ℂ → ℂ)
    (hpos : ∀ z, 0 ≤ F z) (hhom : ∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z)
    (hin : ∀ z ∈ D, ‖z-v‖ ≤ R → F (z-v) ≤ ‖z-v‖^2*(f z-f v))
    (hout : ∀ z ∈ D, R ≤ ‖z-v‖ → t*‖z-v‖^4 ≤ f z-f v)
    (hV : ∀ z : ℂ, z≠0 → ‖z‖<64 → ‖z⁻¹‖<64 → AnalyticAt ℂ V z ∧ ‖V z‖≤M)
    (he : ∀ z : ℂ, ‖z‖=1 → F z=ellipticHomogeneousChordModel a (H+2*c*v) (-c*conj v) z+(V z).re)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ D,
      t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ f z-f v) :
    let W := max (3010560000*M) (48*t*R^2)
    ‖c‖*‖v‖ ≤ W ∧ ‖H‖ ≤ 3*W :=
  (elliptic_rejected_laurent_coefficients ht hR hM V hpos hhom hin hout hV he hfail).1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
