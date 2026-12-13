import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellChordTailDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLaurentPolynomial

/-! # The exact sampled holomorphic Taylor remainder evaluated along a signed chord -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticPlanePoint (v : ℂ) : Fin 2 → ℝ := ![v.re,v.im]

def ellipticLaurentDirection (w : ℂ) : Fin 2 → ℂ :=
  ![(w+w⁻¹)/2,(w-w⁻¹)/(2*I)]

def ellipticLaurentPlane (v : ℂ) (z : ℂ × ℂ) : Fin 2 → ℂ :=
  realSlice (ellipticPlanePoint v) + z.2 • ellipticLaurentDirection z.1

theorem elliptic_laurent_plane_real (v w : ℂ) (hw : ‖w‖=1) (q : ℝ) :
    ellipticLaurentPlane v (w,q) = realSlice (ellipticPlanePoint (v+(q:ℂ)*w)) := by
  have H : w⁻¹=conj w := inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num)
  have he : ellipticLaurentDirection w=realSlice (ellipticPlanePoint w) := by
    funext j
    fin_cases j <;> apply Complex.ext <;>
      simp [ellipticLaurentDirection,ellipticPlanePoint,realSlice,H,Complex.div_re,Complex.div_im,
        Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring
  rw [ellipticLaurentPlane,he]
  funext j
  fin_cases j <;> simp [realSlice,ellipticPlanePoint,Complex.mul_re,Complex.mul_im,smul_eq_mul] <;> push_cast <;> ring

theorem elliptic_laurent_plane_analytic (v : ℂ) {w q : ℂ} (hw : w≠0) :
    AnalyticAt ℂ (ellipticLaurentPlane v) (w,q) := by
  have hf := (analyticAt_fst (𝕜 := ℂ) (p := (w,q)))
  have hs := (analyticAt_snd (𝕜 := ℂ) (p := (w,q)))
  apply AnalyticAt.add analyticAt_const
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact hs.mul ((hf.add (hf.inv hw)).div analyticAt_const (by norm_num))
  · exact hs.mul ((hf.sub (hf.inv hw)).div analyticAt_const (by norm_num))

theorem elliptic_laurent_plane_bound (v w q : ℂ) {A : ℝ} (hw : ‖w‖≤A) (hi : ‖w⁻¹‖≤A) :
    ‖ellipticLaurentPlane v (w,q)‖ ≤ ‖v‖+A*‖q‖ := by
  have hA := (norm_nonneg w).trans hw
  have hbase : ‖realSlice (ellipticPlanePoint v)‖≤‖v‖ := by
    rw [norm_realSlice_eq]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    fin_cases j
    · exact Complex.abs_re_le_norm v
    · exact Complex.abs_im_le_norm v
  have hdir : ‖ellipticLaurentDirection w‖≤A := by
    apply (pi_norm_le_iff_of_nonneg hA).mpr
    intro j
    fin_cases j
    · change ‖(w+w⁻¹)/2‖≤A
      rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
      exact (norm_add_le ..).trans (by linarith)
    · change ‖(w-w⁻¹)/(2*I)‖≤A
      rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,div_le_iff₀ (by norm_num)]
      exact (norm_sub_le ..).trans (by linarith)
  apply (norm_add_le ..).trans
  rw [norm_smul,mul_comm A]
  exact add_le_add hbase (mul_le_mul_of_nonneg_left hdir (norm_nonneg q))

/-- The second divided difference of the parent remainder in Laurent coordinates. -/
def ellipticParentLaurentTail (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (v : ℂ) : ℂ × ℂ → ℂ :=
  axisSlope (axisSlope (ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v))

/-- The angular and normal variables of the Taylor error both come from the parent
itself. The holomorphic extension across `q=0` is part of the conclusion. -/
theorem elliptic_parent_laurent_tail (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (v : ℂ) {r B : ℝ} (hr : 0<r) (hL : ‖v‖+64*r ≤ (P.L:ℝ)/2) (hB : 0≤B)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ B) :
    let T := ellipticQuarticRemainder P p ∘ ellipticLaurentPlane v
    let V := axisSlope (axisSlope T)
    let R := ‖v‖+64*r
    (∀ w q : ℂ, T (w,q)-T (w,0)-q*axisSlope T (w,0)=q^2*V (w,q)) ∧
    ∀ w : ℂ, w≠0 → ‖w‖<64 → ‖w⁻¹‖<64 → ∀ q ∈ ball (0:ℂ) r,
      AnalyticAt ℂ V (w,q) ∧ ‖V (w,q)‖≤4*(1458*B*R^5+(2*P.K/(P.L:ℝ)^2)*R^6)/r^2 := by
  let U := {w : ℂ | w≠0 ∧ ‖w‖<64 ∧ ‖w⁻¹‖<64}
  obtain ⟨H,H'⟩ := elliptic_parent_chord_division P hp (by positivity : 0<‖v‖+64*r) hL hr hB h₅
    (ellipticLaurentPlane v) (U:=U) (by
      intro w hw q hq
      obtain ⟨hn,hw,hi⟩ := hw
      refine ⟨elliptic_laurent_plane_analytic v hn,(elliptic_laurent_plane_bound v w q hw.le hi.le).trans ?_⟩
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hq).le (by norm_num : (0:ℝ)≤64)))
  exact ⟨H,fun w hn hw hi ↦ H' w ⟨hn,hw,hi⟩⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
