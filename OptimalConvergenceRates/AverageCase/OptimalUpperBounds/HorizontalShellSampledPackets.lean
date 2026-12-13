import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellAnalyticPackets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSampledRoots
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRootContinuation

/-! # Conjugation-compatible quadratic packets for the sampled signed section -/

noncomputable section

open Set Metric
open scoped ComplexConjugate ComplexOrder Topology
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Two conjugate pairs and their uniformly bounded, nonvanishing analytic unit. -/
def HorizontalAxisPackets (f : ℂ → ℂ) (R a₄ : ℝ) : Prop :=
  ∃ (a b : ℂ) (u : ℂ → ℂ), 0 ≤ a.im ∧ 0 ≤ b.im ∧ ‖a‖ ≤ R/2 ∧ ‖b‖ ≤ R/2 ∧
    AnalyticOnNhd ℂ u (ball 0 R) ∧ ∀ z : ℂ, ‖z‖ ≤ R →
      a₄/2 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2*a₄ ∧
      f z = u z * ((z-a)*(z-conj a)*(z-b)*(z-conj b))

private theorem TaylorParent.axis_packets (T : TaylorParent 2) {R a₄ : ℝ}
    (hR : 0 < R) (hL : R ≤ T.L) (ha : 0 < a₄) (r : Fin 4 → ℂ) (u : ℂ → ℂ)
    (hr : ∀ i, ‖r i‖ ≤ R/2) (hu : AnalyticOnNhd ℂ u (ball 0 R))
    (h : ∀ z : ℂ, ‖z‖ ≤ R → a₄/2 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2*a₄ ∧
      T.f (Pi.single 0 z) = u z * ∏ i, (z-r i)) :
    HorizontalAxisPackets (fun z ↦ T.f (Pi.single 0 z)) R a₄ := by
  let f (z : ℂ) := T.f (Pi.single 0 z)
  have he (x : ℝ) : realSlice (Pi.single (0:Fin 2) x) = Pi.single 0 (x:ℂ) := by
    ext i
    by_cases h : i = 0 <;> simp [realSlice, h]
  have hf : AnalyticOnNhd ℂ f (ball 0 R) := by
    intro z hz
    let L := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 0
    have hmem : L z ∈ closedBall 0 T.L := by
      rw [mem_closedBall_zero_iff]
      simpa only [L,ContinuousLinearMap.single_apply,Pi.norm_single] using
        (mem_ball_zero_iff.mp hz).le.trans hL
    exact (T.family.analytic _ hmem).comp (L.analyticAt z)
  have hn : NonnegativeDiameter f R := by
    intro x hx
    change 0 ≤ T.f (Pi.single 0 (x:ℂ))
    rw [← he]
    apply T.family.nonnegative
    rw [Pi.norm_single]
    exact (by simpa only [Complex.norm_real] using (mem_ball_zero_iff.mp hx).le.trans hL)
  have hunit (z : ℂ) (hz : z ∈ ball 0 R) : u z ≠ 0 :=
    norm_ne_zero_iff.mp ((lt_of_lt_of_le (by linarith : 0 < a₄/2)
      (h z (mem_ball_zero_iff.mp hz).le).1).ne')
  obtain ⟨a,b,ha',hb',heq⟩ := horizontal_conjugate_quadratic_pairs hf hu hunit hn
    (r := r) (fun i ↦ mem_ball_zero_iff.mpr (by linarith [hr i]))
    (fun z hz ↦ (h z (mem_ball_zero_iff.mp hz).le).2.2)
  have hbound (z : ℂ) (hz : (∏ i, (z-r i)) = 0) : ‖z‖ ≤ R/2 := by
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (sub_eq_zero.mp hi) ▸ hr i
  exact ⟨a,b,u,ha',hb',hbound a (by simp [heq a]),hbound b (by simp [heq b]),hu,
    fun z hz ↦ ⟨(h z hz).1,(h z hz).2.1,(h z hz).2.2.trans (by rw [heq])⟩⟩

/-- On the actual sampled signed section the large-quartic alternative gives two
conjugate root pairs, uniformly enclosed in the inner half disk, or the physical cap. -/
theorem signed_horizontal_quadratic_packets {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ B₀ C S₀ ε : ℝ, 0 < B₀ ∧ 0 < C ∧ 1 ≤ S₀ ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r →
      1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A b) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      HorizontalAxisPackets (fun z ↦ S.signedProfile hr hj A b (Pi.single 0 z)) S₀ a₄ ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,S₀,ε₁,hB,hC,hS₀,hε₁,H₁⟩ := signed_horizontal_four_roots hM ht hQ hG hZ hW hη
  obtain ⟨D,ε₂,_,hε₂,H₂⟩ := signed_vertex_parent hM ht hG hZ hC (zero_le_one.trans hS₀)
  refine ⟨B₀,C,S₀,min ε₁ ε₂,hB,hC,hS₀,lt_min hε₁ hε₂,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε q hq hfour a₄ h₄
  rcases H₁ S hr hj hA b hPr hG' hZ' (hτε.trans (min_le_left ..)) q hq hfour h₄ with hroots | hcap
  · left
    obtain ⟨T,hT,hL,_⟩ := H₂ S hr hj hA b hG' hZ' (hτε.trans (min_le_right ..))
    obtain ⟨r₀,u,hr₀,hu,h⟩ := hroots
    rw [← hT] at h ⊢
    exact T.axis_packets (zero_lt_one.trans_le hS₀) (by linarith) (hη.trans_le h₄) r₀ u hr₀ hu h
  · exact Or.inr hcap


/-- Horizontal and transverse rescaling of the signed profile is itself a signed profile.
This permits use of the existing physical cap transport for an anisotropic strip. -/
theorem SampledPlanarResidual.horizontal_signed_rescaling {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A X Y : ℝ} (hr : 0 < r) (hj : 0 < j) (hX : 0 < X) (hY : 0 < Y)
    (e : ℝ) (z : Fin 2 → ℂ) :
    S.signedProfile (mul_pos hr hX) (div_pos (mul_pos hj hX) hY) (A/X^4) e z =
      S.signedProfile hr hj A e ![(X:ℂ)*z 0,(Y:ℂ)*z 1] := by
  have hn : a^4 / ((A/X^4)*(r*X)^4) = a^4/(A*r^4) := by
    congr 1
    field_simp
  have hs : (r*X)/(a*(j*X/Y)) = r/(a*j)*Y := by field_simp
  simp only [SampledPlanarResidual.signedProfile,signedChartFrame_complex,hn,hs,
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul,Complex.ofReal_div]
  congr 2
  funext i
  fin_cases i <;> dsimp <;> field_simp [show (Y:ℂ) ≠ 0 by exact_mod_cast hY.ne'] <;> ring


/-- Pull a certificate at nonnegative height on an arbitrary horizontal rectangle back
onto the original sampled cap, with its exact physical amplitude scaling. -/
theorem SampledPlanarResidual.lift_shifted_horizontal_certificate {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A X Y B₀ η : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (hX : 0 < X) (hY : 0 < Y)
    (e : ℝ) (m : ℕ) (hPr : P.r = r) (hx : 4*(1+|e|)*Q ≤ X) (hy : 4*Q*j ≤ Y)
    (hη : 0 ≤ η) (H₀ : LocalSquareFactors (fun z : Fin 2 → ℂ ↦
      S.signedProfile hr hj A e ![(X:ℂ)*z 0,(Y:ℂ)*z 1]) (1/4) η B₀ m) :
    let ν := a^4/(A*r^4)
    let k := 2/(δ^2*a^4)
    chartCertificate P.f (pathRadiusFraction c (3+h)*P.r) (k⁻¹*(ν⁻¹*η))
      (max (2*B) (k⁻¹*max (ν⁻¹*B₀) (2*H^2))) (m+2*(1+h)^2+((3+h)-2)) := by
  intro ν k
  have hn : a^4 / ((A/X^4)*(r*X)^4) = ν := by dsimp [ν]; congr 1; field_simp
  have hs : (r*X)/(a*(j*X/Y)) = Y*(r/(a*j)) := by field_simp <;> ring
  have ht : (r*X)/(a*(j*X/Y))*(j*X/Y) = X*(r/a) := by field_simp <;> ring
  have H' : chartCertificate
      (S.signedProfile (mul_pos hr hX) (div_pos (mul_pos hj hX) hY) (A/X^4) e) (1/4) η B₀ m := by
    refine ⟨η,m,hη,le_rfl,le_rfl,?_⟩
    have he := funext (S.horizontal_signed_rescaling (A:=A) hr hj hX hY e)
    rw [he]
    exact H₀
  have HC := S.lift_signed_certificate (mul_pos hr hX) (div_pos (mul_pos hj hX) hY)
    (div_pos hA (pow_pos hX _)) e m (by
      rw [ht,hPr]
      calc _ = ((1+|e|)*Q)*(r/a) := by ring
           _ ≤ (X/4)*(r/a) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
           _ = _ := by ring) (by
      rw [hs,hPr]
      calc _ = (Q*j)*(r/(a*j)) := by field_simp
           _ ≤ (Y/4)*(r/(a*j)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
           _ = _ := by ring) H'
  simpa only [hn] using HC

/-- Pull a zero-height certificate on a rectangle with arbitrary axis lengths back to the
original sampled cap. The height stays zero and the amplitude rescaling is the signed one. -/
theorem SampledPlanarResidual.lift_horizontal_certificate {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {r j A X Y B₀ : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (hX : 0 < X) (hY : 0 < Y)
    (e : ℝ) (m : ℕ) (hPr : P.r = r) (hx : 4*(1+|e|)*Q ≤ X) (hy : 4*Q*j ≤ Y)
    (H₀ : LocalSquareFactors (fun z : Fin 2 → ℂ ↦
      S.signedProfile hr hj A e ![(X:ℂ)*z 0,(Y:ℂ)*z 1]) (1/4) 0 B₀ m) :
    let ν := a^4/(A*r^4)
    let k := 2/(δ^2*a^4)
    chartCertificate P.f (pathRadiusFraction c (3+h)*P.r) 0
      (max (2*B) (k⁻¹*max (ν⁻¹*B₀) (2*H^2))) (m+2*(1+h)^2+((3+h)-2)) := by
  simpa only [mul_zero] using S.lift_shifted_horizontal_certificate hr hj hA hX hY e m hPr
    hx hy (le_refl 0) H₀

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
