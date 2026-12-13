import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentMinima
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentModel
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellProjectMinimum

/-! # The nonnegative projective signed minimum of an actual normalized Taylor parent -/

noncomputable section
open Set Metric Complex Finset Filter Topology
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_projective_minimum (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R τ D : ℝ} (hR : 0<R) (hR₁ : R≤1)
    (hτ : 0≤τ) (hτR : τ≤R^2) (hD : 0≤D) (hsmall : ellipticChordErrorConstant D^2*τ≤1)
    (hv : ‖v‖≤R) (hc : ‖c‖≤D*τ) (hT : ‖T‖≤D*τ) (hk : ‖k‖≤D*τ)
    (hL : ‖v‖+64*(200*R)≤(P.L:ℝ)/2) (hK : 2*P.K/(P.L:ℝ)^2≤D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖≤4*R → ellipticParentValue P v≤ellipticParentValue P z) :
    let C := ellipticChordErrorConstant D
    let A := 2*(Complex.normSq v-a)+(T*v).re
    ∃ F : ℂ → ℝ, ∃ V : ℂ → ℂ, (∀ z, 0≤F z) ∧ (∀ (r : ℝ) (z : ℂ), F ((r:ℂ)*z)=r^4*F z) ∧
      (∀ w ∈ ellipticChordAnnulus, AnalyticAt ℂ V w ∧ ‖V w‖≤(C+3*C^2)*τ*R^2) ∧
      (∀ w : ℂ, ‖w‖=1 → F w=ellipticHomogeneousChordModel A (H+2*c*v) (-c*conj v) w+(V w).re) ∧
      ∀ z : ℂ, ‖z-v‖≤4*R → F (z-v)≤‖z-v‖^2*(ellipticParentValue P z-ellipticParentValue P v) := by
  intro C A
  let E := ellipticParentChordError P p c T k v
  let Q := ellipticSignedParentQuotient P p a H c T k v
  let b (w : ℂ) := -2*(v*conj w).re
  obtain ⟨V,g,hV,hg⟩ := elliptic_parent_real_minima P hp c T k v hR hR₁ hτ hτR hD hsmall
    hv hc hT hk hL hK h₅
  have hb (w : ℂ) (hw : ‖w‖=1) : |b w|≤2*R := by
    dsimp only [b]; rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans (by simpa [norm_mul,hw] using hv)
  have he (w : ℂ) (hw : ‖w‖=1) (q : ℝ) : Q w (b w+q) =
      q^2+ellipticSignedBase a H c T v w+(E (w,q)).re := elliptic_signed_parent_model P p a H c T k v w hw q
  let m (w : ℂ) := b w+g w
  have hm (w : ℂ) (hw : ‖w‖=1) : |m w|≤4*R ∧ ∀ q : ℝ, |q|≤4*R → Q w (m w)≤Q w q := by
    obtain ⟨h₁,_,h₃⟩ := hg w hw
    refine ⟨(abs_add_le ..).trans (by linarith only [hb w hw,h₁,hR]),?_⟩
    intro q hq
    have hh : |q-b w|≤8*R := (abs_sub ..).trans (by linarith only [hb w hw,hq,hR])
    have H₀ := he w hw (q-b w)
    rw [show b w+(q-b w)=q by ring] at H₀
    change Q w (b w+g w)≤_
    rw [he w hw,H₀]
    linarith only [h₃ _ hh]
  have HQ (w : ℂ) (hw : ‖w‖=1) : ContinuousAt (Q w) 0 ∧ ∀ q : ℝ,
      ellipticParentValue P (v+(q:ℂ)*w)-ellipticParentValue P v=q^2*Q w q := by
    have hn : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
    have ht := (elliptic_parent_laurent_tail P hp v (by positivity : 0<200*R) hL (mul_nonneg hD hτ) h₅).2
    have hZ := (ht w hn (by linarith only [hw]) (by rw [norm_inv,hw]; norm_num) 0 (mem_ball_self (by positivity))).1
    have hA : AnalyticAt ℂ (fun q : ℂ ↦ ellipticParentLaurentTail P p v (w,q)) 0 :=
      hZ.comp (analyticAt_const.prod analyticAt_id)
    have hlocal : IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0 := by
      filter_upwards [ball_mem_nhds (0:ℝ) (show 0<4*R by positivity)] with q hq
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hmin (v+(q:ℂ)*w) (by
        simpa [norm_mul,hw] using (mem_ball_zero_iff.mp hq).le)
    exact ⟨elliptic_signed_parent_continuous P p a H c T k v w hA,
      elliptic_centered_parent_chord P p d a l H c T k v w hw hjet hlocal hA⟩
  obtain ⟨F,hpos,hhom,hmatch,hin⟩ := elliptic_project_signed_minimum (ellipticParentValue P) Q m v
    (by positivity : 0<4*R) hmin HQ hm
  refine ⟨F,V,hpos,hhom,hV,?_,hin⟩
  intro w hw
  rw [hmatch w hw,show m w=b w+g w by rfl,he w hw,(hg w hw).2.1]
  simp only [ellipticSignedBase,ellipticHomogeneousChordModel,A,hw,one_pow,mul_one,Complex.sub_re,
    neg_mul,Complex.neg_re]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
