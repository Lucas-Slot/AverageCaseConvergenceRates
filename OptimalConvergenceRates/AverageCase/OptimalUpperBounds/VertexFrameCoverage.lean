import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledVertexParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrame

/-! Covering the original sampled cap by a disk centered at the real vertex.
The inverse orthogonal frame is affine on the complex bidisk and real on the
physical slice. Heights and amplitudes include the signed chart normalization. -/

noncomputable section

open Set Metric Complex
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexComplexDot (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) : ℂ := (e 0 : ℂ)*z 0+(e 1 : ℂ)*z 1

theorem vertexComplexDot_bound {e : Fin 2 → ℝ} (he : ‖e‖ ≤ 1) (z : Fin 2 → ℂ) :
    ‖vertexComplexDot e z‖ ≤ 2*‖z‖ := by
  have H (i : Fin 2) : ‖(e i : ℂ)*z i‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm e i).trans he)).trans (norm_le_pi_norm z i)
  apply (norm_add_le ..).trans
  linarith only [H 0,H 1]

theorem vertexComplexDot_analytic (e : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    AnalyticAt ℂ (vertexComplexDot e) z :=
  (analyticAt_const.mul ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)).add
    (analyticAt_const.mul ((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z))

theorem vertex_frame_coverage {f : (Fin 2 → ℂ) → ℂ} (x e : Fin 2 → ℝ)
    (he : e 0^2+e 1^2=1) {l r R η B : ℝ} {m : ℕ} (hl : 0 < l)
    (hcover : 2*(R+‖x‖) ≤ l*r)
    (H : LocalSquareFactors (f ∘ vertexFrameChart x (l • vertexNormal e) (l • e)) r η B m) :
    LocalSquareFactors f R η B m := by
  let n := vertexNormal e
  obtain ⟨he₀,hn₀⟩ := vertexFrame_norm he
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
    ![vertexComplexDot n (z-realSlice x)/l,vertexComplexDot e (z-realSlice x)/l]
  apply H.pullback φ
  · intro z _
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i <;> apply AnalyticAt.div_const <;>
      exact (vertexComplexDot_analytic _ _).comp (analyticAt_id.sub analyticAt_const)
  · intro z hz
    have hr : 0 ≤ r := by
      apply nonneg_of_mul_nonneg_right _ hl
      exact (by have := (norm_nonneg z).trans hz; positivity : 0 ≤ 2*(R+‖x‖)).trans hcover
    have hz' : ‖z-realSlice x‖ ≤ R+‖x‖ := by
      have hh := norm_sub_le z (realSlice x)
      rw [norm_realSlice_eq] at hh
      exact hh.trans (add_le_add hz le_rfl)
    have H' (u : Fin 2 → ℝ) (hu : ‖u‖ ≤ 1) : ‖vertexComplexDot u (z-realSlice x)/(l : ℂ)‖ ≤ r := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_le_iff₀ hl,mul_comm r]
      exact (vertexComplexDot_bound hu _).trans ((mul_le_mul_of_nonneg_left hz' (by norm_num)).trans hcover)
    apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i; fin_cases i
    · exact H' n hn₀
    · exact H' e he₀
  · intro v _
    let y : Fin 2 → ℝ := ![vertexDot n (v-x)/l,vertexDot e (v-x)/l]
    have hy : φ (realSlice v) = realSlice y := by
      funext i; fin_cases i <;> simp [φ,realSlice,y,vertexComplexDot,vertexDot]
    refine ⟨y,hy,?_⟩
    change f (realSlice v) = f (vertexFrameChart x (l • n) (l • e) (realSlice y))
    rw [vertexFrameChart_real]
    apply congrArg (fun q ↦ f (realSlice q))
    have h₀ : y 0*l = vertexDot n (v-x) := div_mul_cancel₀ _ hl.ne'
    have h₁ : y 1*l = vertexDot e (v-x) := div_mul_cancel₀ _ hl.ne'
    rw [smul_smul,smul_smul,h₀,h₁,add_assoc,add_comm (vertexDot n (v-x) • n),← vertexFrame_decomposition he]
    abel

theorem SampledPlanarResidual.lift_signed_certificate {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A r₀ η C : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ) (m : ℕ)
    (hx : (1+|b|)*(Q*(P.r/a)) ≤ r₀*(r/(a*j)*j)) (hy : Q*(P.r/a) ≤ r₀*(r/(a*j)))
    (hs : chartCertificate (S.signedProfile hr hj A b) r₀ η C m) :
    let ν := a^4/(A*r^4)
    let k := 2/(δ^2*a^4)
    chartCertificate P.f (pathRadiusFraction c (3+h)*P.r) (k⁻¹*(ν⁻¹*η))
      (max (2*B) (k⁻¹*max (ν⁻¹*C) (2*H^2))) (m+2*(1+h)^2+((3+h)-2)) := by
  intro ν k
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  let s := r/(a*j)
  have hsp : 0 < s := div_pos hr (mul_pos ha hj)
  let T := signedChartFrame hsp.ne' hj.ne' b
  let g (z : Fin 2 → ℂ) := (ν : ℂ)*S.b z
  obtain ⟨u,i,hu,hu',hi,hsq⟩ := hs
  have hh := hsq.pullback (g := g) (complexFrame T.symm) (fun z _ ↦ (complexFrame T.symm).analyticAt z)
    (signedChartFrame_covers hsp hj b hx hy) (fun x _ ↦ ⟨T.symm x,complexFrame_real _ _,
      by simp [SampledPlanarResidual.signedProfile,g,ν,T,s,complexFrame_real]⟩)
  have hres := LocalSquareFactors.rescale_amplitude (a := 1) (b := ν⁻¹) (f := S.b) zero_lt_one
    (inv_nonneg.mpr hν.le) hh (by intro x _; simp [g,← mul_assoc,hν.ne'])
  rw [one_mul] at hres
  refine ⟨k⁻¹*(ν⁻¹*u),i+2*(1+h)^2+((3+h)-2),by positivity,?_,by omega,S.lift_factors hres⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hν.le)) (inv_nonneg.mpr hk.le)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
