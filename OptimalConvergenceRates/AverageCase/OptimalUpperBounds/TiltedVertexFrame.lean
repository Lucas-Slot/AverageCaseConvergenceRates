import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTiltedRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexFrameCoverage

/-! Norms, coverage, and real Taylor coefficient bounds for the dilated
orthogonal frame at a critical direction of the quartic. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_tilted_norm {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) {s l : ℝ}
    (hs : |s| ≤ 1) (hl : 0 ≤ l) :
    ‖vertexTiltedWeak e s l‖ ≤ 2*l ∧ ‖vertexTiltedNormal e s l‖ ≤ 2*l := by
  obtain ⟨he',hn⟩ := vertexFrame_norm he
  have H (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) : ‖s • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans hv
  have h₁ := (norm_add_le e (s • vertexNormal e)).trans (add_le_add he' (H _ hn))
  have h₂ := (norm_sub_le (vertexNormal e) (s • e)).trans (add_le_add hn (H _ he'))
  norm_num at h₁ h₂
  unfold vertexTiltedWeak vertexTiltedNormal
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hl,mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left h₁ hl,mul_le_mul_of_nonneg_left h₂ hl⟩

theorem vertex_tilted_coverage {f : (Fin 2 → ℂ) → ℂ} (x e : Fin 2 → ℝ)
    (he : e 0^2+e 1^2=1) (s : ℝ) {l r R η B : ℝ} {m : ℕ} (hl : 0 < l) (hr : 0 ≤ r)
    (hcover : 2*(R+‖x‖) ≤ l*r)
    (H : chartCertificate (f ∘ vertexFrameChart x (vertexTiltedNormal e s l) (vertexTiltedWeak e s l)) r η B m) :
    chartCertificate f R η B m := by
  let d := Real.sqrt (1+s^2)
  have hd : 1 ≤ d := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith only [sq_nonneg s]
  have hd' := zero_lt_one.trans_le hd
  have hsq : d^2=1+s^2 := Real.sq_sqrt (by positivity)
  let u := d⁻¹ • (e+s • vertexNormal e)
  have hu : u 0^2+u 1^2=1 := by
    change (d⁻¹*(e 0+s*(-e 1)))^2+(d⁻¹*(e 1+s*e 0))^2=1
    field_simp [hd'.ne']
    nlinarith only [hsq,he,congrArg (fun t : ℝ ↦ t*s^2) he]
  have hE : (l*d) • u = vertexTiltedWeak e s l := by
    change (l*d) • (d⁻¹ • _) = l • _
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hd'.ne',mul_one]
  have hN : (l*d) • vertexNormal u = vertexTiltedNormal e s l := by
    ext i
    fin_cases i
    · change l*d*(-(d⁻¹*(e 1+s*e 0))) = l*(-e 1-s*e 0)
      field_simp [hd'.ne'] <;> ring
    · change l*d*(d⁻¹*(e 0+s*(-e 1))) = l*(e 0-s*e 1)
      field_simp [hd'.ne'] <;> ring
  obtain ⟨a,k,ha,ha',hk,hsq'⟩ := H
  refine ⟨a,k,ha,ha',hk,vertex_frame_coverage x u hu (mul_pos hl hd') (hcover.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hl.le hd) hr)) ?_⟩
  rwa [hN,hE]

theorem vertex_frame_coeff_bound (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    {n e : Fin 2 → ℝ} {D : ℝ} (hn : ‖n‖ ≤ D) (he : ‖e‖ ≤ D) (i j : ℕ) :
    |vertexJetCoeff (vertexFrameSeries p n e) i j| ≤ ‖iteratedFDeriv ℝ (i+j) (realChartValue P.f) x‖*D^(i+j) := by
  rw [vertex_frame_coeff P hx hp]
  let T := iteratedFDeriv ℝ (i+j) (realChartValue P.f) x
  let v := vertexAxes e n (i+j) i
  have hden : 1 ≤ (((i+j-i).factorial : ℝ)*i.factorial) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)
  change |T v/(((i+j-i).factorial : ℝ)*i.factorial)| ≤ ‖T‖*D^(i+j)
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hden)]
  apply (div_le_self (abs_nonneg _) hden).trans ((T.le_opNorm v).trans _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hv (u : Fin (i+j)) : ‖v u‖ ≤ D := by
    dsimp only [v,vertexAxes]; split <;> assumption
  simpa using prod_le_prod₀ (s := univ) (fun u _ ↦ norm_nonneg (v u)) (fun u _ ↦ hv u)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
