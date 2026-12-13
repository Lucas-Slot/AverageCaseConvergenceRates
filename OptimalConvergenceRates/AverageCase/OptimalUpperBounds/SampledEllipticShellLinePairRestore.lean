import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthCertificates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePair

/-! # Restoring the subtracted line-pair square in an actual chart certificate -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticAffineLine (n v : ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (n.re:ℂ)*(z 0-(v.re:ℂ))+(n.im:ℂ)*(z 1-(v.im:ℂ))

def ellipticLinePairSquare (t : ℝ) (n m v : ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (t:ℂ)*(ellipticAffineLine n v z*ellipticAffineLine m v z)^2

theorem elliptic_linepair_value (n m v : ℂ) (t : ℝ) (x : Fin 2 → ℝ) :
    let z := (x 0:ℂ)+(x 1:ℂ)*I
    ellipticLinePairSquare t n m v (realSlice x) =
      ((t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2:ℝ):ℂ) := by
  intro z
  have H (n : ℂ) : ellipticAffineLine n v (realSlice x)=(((conj n*(z-v)).re:ℝ):ℂ) := by
    dsimp [ellipticAffineLine,realSlice,z]
    simp [Complex.mul_re,Complex.mul_im]
  rw [ellipticLinePairSquare,H,H]
  push_cast; ring

theorem elliptic_affine_line_norm (a v : ℂ) (ha : ‖a‖=1) {r : ℝ} (z : Fin 2 → ℂ) (hz : ‖z‖≤r) :
    ‖ellipticAffineLine a v z‖≤2*(r+‖v‖) := by
  have H (j : Fin 2) (u : ℝ) (hu : |u| ≤ ‖v‖) : ‖z j-(u:ℂ)‖ ≤ r+‖v‖ :=
    (norm_sub_le ..).trans (add_le_add ((norm_le_pi_norm z j).trans hz) (by simpa [Real.norm_eq_abs] using hu))
  have L (p : ℝ) (hp : |p| ≤ ‖a‖) (j : Fin 2) (u : ℝ) (hu : |u| ≤ ‖v‖) :
      ‖(p:ℂ)*(z j-(u:ℂ))‖ ≤ r+‖v‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp.trans_eq ha)).trans (H _ _ hu)
  apply (norm_add_le ..).trans
  linarith only [L a.re (Complex.abs_re_le_norm a) 0 v.re (Complex.abs_re_le_norm v),
    L a.im (Complex.abs_im_le_norm a) 1 v.im (Complex.abs_im_le_norm v)]

theorem elliptic_affine_line_analytic (a v : ℂ) (z : Fin 2 → ℂ) : AnalyticAt ℂ (ellipticAffineLine a v) z :=
  (analyticAt_const.mul (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const)).add
    (analyticAt_const.mul (((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const))

theorem elliptic_linepair_complex (n m v : ℂ) (hn : ‖n‖=1) (hm : ‖m‖=1)
    {t : ℝ} (ht : 0≤t) (z : Fin 2 → ℂ) :
    AnalyticAt ℂ (ellipticLinePairSquare t n m v) z ∧
      ‖ellipticLinePairSquare t n m v z‖≤16*t*(‖z‖+‖v‖)^4 := by
  refine ⟨analyticAt_const.mul (((elliptic_affine_line_analytic n v z).mul
    (elliptic_affine_line_analytic m v z)).pow 2),?_⟩
  rw [ellipticLinePairSquare,norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  calc _ ≤ t*(2*(‖z‖+‖v‖)*(2*(‖z‖+‖v‖)))^2 := by
         gcongr <;> first | exact elliptic_affine_line_norm n v hn z le_rfl
                          | exact elliptic_affine_line_norm m v hm z le_rfl
       _ = _ := by ring

theorem elliptic_linepair_factor (n m v : ℂ) (hn : ‖n‖=1) (hm : ‖m‖=1) {r t : ℝ}
    (hr : 0≤r) (ht : 0≤t) :
    LocalSquareFactors (ellipticLinePairSquare t n m v) r 0 (16*t*(r+‖v‖)^4) 1 := by
  let g (z : Fin 2 → ℂ) := (Real.sqrt t:ℂ)*(ellipticAffineLine n v z*ellipticAffineLine m v z)
  have he (z : Fin 2 → ℂ) : ellipticLinePairSquare t n m v z=g z^2 := by
    dsimp only [ellipticLinePairSquare,g]
    rw [mul_pow ((Real.sqrt t:ℝ):ℂ) (ellipticAffineLine n v z*ellipticAffineLine m v z) 2,
      ←Complex.ofReal_pow,Real.sq_sqrt ht]
  refine ⟨fun _ ↦ g,?_,?_⟩
  · intro j z hz
    refine ⟨analyticAt_const.mul ((elliptic_affine_line_analytic n v z).mul (elliptic_affine_line_analytic m v z)),?_⟩
    rw [show ‖g z‖^2=t*‖ellipticAffineLine n v z‖^2*‖ellipticAffineLine m v z‖^2 by
      simp only [g,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
        Real.sq_sqrt ht]; ring]
    calc _ ≤ t*(2*(r+‖v‖))^2*(2*(r+‖v‖))^2 := by gcongr <;> first | exact elliptic_affine_line_norm n v hn z hz | exact elliptic_affine_line_norm m v hm z hz
         _ = _ := by ring
  · intro x hx
    refine ⟨fun j ↦ ?_,by simpa only [Complex.ofReal_zero,add_zero,Fin.sum_univ_one] using he (realSlice x)⟩
    simp [g,ellipticAffineLine,realSlice,Complex.mul_im,Complex.sub_im]

theorem elliptic_restore_linepair {f : (Fin 2 → ℂ) → ℂ} {n m v : ℂ} (hn : ‖n‖=1) (hm : ‖m‖=1)
    {r t B : ℝ} (hr : 0≤r) (ht : 0≤t) {s : ℕ}
    (H : LocalSquareFactors (fun z ↦ f z-ellipticLinePairSquare t n m v z) r 0 B s) :
    LocalSquareFactors f r 0 (max B (16*t*(r+‖v‖)^4)) (s+1) :=
  H.combine (elliptic_linepair_factor n m v hn hm hr ht) (fun _ _ ↦ by simp)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
