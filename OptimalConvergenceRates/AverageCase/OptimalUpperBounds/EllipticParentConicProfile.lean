import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBalancedHarmonicCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellDiskJets

/-! Reconstruction of the true centered Taylor parent in conic coordinates.
The mixed cubic is retained at a sampled center. -/

noncomputable section

open Set Metric Complex Finset Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticCartesianCoordinates (w : ℂ × ℂ) : Fin 2 → ℂ :=
  ![(w.1+w.2)/2,(w.1-w.2)/(2*I)]

theorem ellipticCartesianCoordinates_analytic (w : ℂ × ℂ) : AnalyticAt ℂ ellipticCartesianCoordinates w := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (analyticAt_fst.add analyticAt_snd).div_const
  · exact (analyticAt_fst.sub analyticAt_snd).div_const

theorem ellipticCartesianCoordinates_norm (w : ℂ × ℂ) : ‖ellipticCartesianCoordinates w‖ ≤ ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr
  intro i
  have ha : ‖w.1‖ ≤ ‖w‖ := le_max_left .. 
  have hb : ‖w.2‖ ≤ ‖w‖ := le_max_right ..
  fin_cases i
  · change ‖(w.1+w.2)/2‖ ≤ _
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    linarith only [norm_add_le w.1 w.2,ha,hb]
  · change ‖(w.1-w.2)/(2*I)‖ ≤ _
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,div_le_iff₀ (by norm_num)]
    linarith only [norm_sub_le w.1 w.2,ha,hb]

theorem ellipticCartesianCoordinates_real {w : ℂ × ℂ} (hw : w.2=conj w.1) :
    ellipticCartesianCoordinates w = realSlice (ellipticPlanePoint w.1) := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [ellipticCartesianCoordinates,ellipticPlanePoint,
    realSlice,hw,Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem ellipticCartesianCoordinates_null (z : Fin 2 → ℂ) :
    ellipticCartesianCoordinates (ellipticNullCoordinates z) = z := by
  funext i
  fin_cases i <;> norm_num [ellipticCartesianCoordinates,ellipticNullCoordinates] <;>
    field_simp [Complex.I_ne_zero] <;> ring

def ellipticTaylorHarmonics (l H c k : ℂ) : Fin 4 → ℂ := ![l/2,H/2,c/2,k/2]

def ellipticMixedCubic (T : ℂ) (w : ℂ × ℂ) := ((T*w.1+conj T*w.2)/2)*(w.1*w.2)

def ellipticParentPerturbation (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (h : Fin 4 → ℂ) (T : ℂ) (w : ℂ × ℂ) :=
  ellipticConicModes h w+ellipticMixedCubic T w+ellipticQuarticRemainder P p (ellipticCartesianCoordinates w)

theorem elliptic_taylor_modes_real (l H c k z : ℂ) :
    ellipticConicModes (ellipticTaylorHarmonics l H c k) (z,conj z) =
      (((l*z+H*z^2+c*z^3+k*z^4).re : ℝ) : ℂ) := by
  let v := l*z+H*z^2+c*z^3+k*z^4
  have he : (v+conj v)/2=(v.re:ℂ) := by apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  rw [←show v.re = (l*z+H*z^2+c*z^3+k*z^4).re from rfl,←he]
  have htwo : conj (2:ℂ)=2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [ellipticConicModes,ellipticTaylorHarmonics,v,Fin.sum_univ_four,htwo] <;> ring

theorem elliptic_mixed_cubic_real (T z : ℂ) :
    ellipticMixedCubic T (z,conj z) = (((T*z).re*Complex.normSq z : ℝ) : ℂ) := by
  have he : (T*z+conj (T*z))/2 = ((T*z).re:ℂ) := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  simp only [map_mul] at he
  simp only [ellipticMixedCubic,he,Complex.mul_conj,Complex.ofReal_mul]

theorem elliptic_parent_profile_real (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k : ℂ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z) :
    ∀ w : ℂ × ℂ, w.2=conj w.1 →
      ellipticPhysicalProfile a d (ellipticParentPerturbation P p (ellipticTaylorHarmonics l H c k) T) w =
        P.f (ellipticCartesianCoordinates w) := by
  intro w hw
  have hr : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (P.f (realSlice x)).im=0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) (show 0 < (P.L:ℝ) from P.radius_pos)] with x hx
    exact (Complex.nonneg_iff.mp (P.family.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  let y := realSlice (ellipticPlanePoint w.1)
  have hsum : ∑ j ∈ range 5, p j (fun _ ↦ y) = ((d+ellipticCenteredPolynomial a l H c T k w.1:ℝ):ℂ) := by
    apply Complex.ext
    · exact hjet _
    · simp only [Complex.im_sum,Complex.ofReal_im,y,real_diagonal_taylor hp hr,Finset.sum_const_zero]
  have hw' : w=(w.1,conj w.1) := Prod.ext rfl hw
  have hm := elliptic_taylor_modes_real l H c k w.1
  have hT := elliptic_mixed_cubic_real T w.1
  rw [←hw'] at hm hT
  simp only [ellipticPhysicalProfile,ellipticParentPerturbation,hm,hT,ellipticQuarticRemainder,
    ellipticCartesianCoordinates_real hw]
  change _ + (_ + (_ - ∑ j ∈ range 5, p j (fun _ ↦ y))) = _
  rw [hsum,hw,Complex.mul_conj]
  dsimp only [ellipticCenteredPolynomial]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
