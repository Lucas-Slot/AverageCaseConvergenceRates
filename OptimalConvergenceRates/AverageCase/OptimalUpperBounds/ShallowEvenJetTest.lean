import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowFifthCoefficients
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowDepthScale

/-! At the square-root depth radius, positivity supplies both axial
fifth coefficients. The shallow certificate therefore needs only
the weighted lower slots and the real axial quartic depths. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowJetCutoff (K A b : ℝ) : ℝ :=
  let Z := 3*(2048*(2*A+1+K))+8192*K+1
  min (1/8) (b/Z) * min (1/4) (b/Z)

theorem shallow_even_jet_test {K A b : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ c θ : ℝ, 0 < c ∧ c ≤ 1/8 ∧ 0 < θ ∧ θ ≤ c/4 ∧ θ = shallowJetCutoff K A b ∧
    ∀ (P : StoppingInput 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → P.K ≤ K → ∀ {h : ℝ}, 0 < h →
      ∀ (r t : DiskCompression), 0 < (r : ℝ) → 0 < (t : ℝ) →
      let L := (P.L : ℝ)
      let T := c*min (r : ℝ) (t : ℝ)*L
      let F (k i : ℕ) := h^k/h^4*(realBinaryRow p k).coeff i
      h ≤ θ*(min (r : ℝ) (t : ℝ)*L) →
      (∀ k ≤ 3, ∀ i ≤ k, |F k i| ≤ A ∧ |F k i| ≤ A*(r : ℝ)^(2-(k-i)) ∧ |F k i| ≤ A*(t : ℝ)^(2-i)) →
      (|(realBinaryRow p 4).coeff 4| ≤ (r : ℝ)^2 ∨ (r : ℝ) = 1) →
      (|(realBinaryRow p 4).coeff 0| ≤ (t : ℝ)^2 ∨ (t : ℝ) = 1) →
      h ≤ T/4 ∧ T/L ≤ 1/8 ∧ shallowCoefficientTest p T r t b ∧
        8192*P.K*(T/L)^2 ≤ b*min ((r : ℝ)^2) ((t : ℝ)^2) := by
  let J := 2048*(2*A+1+K)
  let Z := 3*J+8192*K+1
  let c := min (1/8) (b/Z)
  let θ := c*min (1/4) (b/Z)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hc : 0 < c := lt_min (by norm_num) (div_pos hb hZ)
  have hc₁ : c ≤ 1/8 := min_le_left ..
  have hZc : c*Z ≤ b := (le_div_iff₀ hZ).mp (min_le_right ..)
  have hθ : 0 < θ := mul_pos hc (lt_min (by norm_num) (div_pos hb hZ))
  have hθc : θ ≤ c/4 := by
    calc _ ≤ c*(1/4) := mul_le_mul_of_nonneg_left (min_le_left ..) hc.le
         _ = _ := by ring
  have hθb : θ*Z ≤ c*b := by
    have H := (le_div_iff₀ hZ).mp (min_le_right .. : min (1/4) (b/Z) ≤ b/Z)
    exact (mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left H hc.le)
  refine ⟨c,θ,hc,hc₁,hθ,hθc,rfl,?_⟩
  intro P p hp hPK h hh r t hr ht L T F hs hlo h₄r h₄t
  have hL : 0 < L := P.radius_pos
  have hm : 0 < min (r : ℝ) (t : ℝ) := lt_min hr ht
  have hT : 0 < T := mul_pos (mul_pos hc hm) hL
  have hsmall : h ≤ T/4 := hs.trans ((mul_le_mul_of_nonneg_right hθc (mul_nonneg hm.le hL.le)).trans_eq (by dsimp only [T]; ring))
  have hTL : T/L ≤ 1/8 := by
    rw [show T/L=c*min (r : ℝ) (t : ℝ) by dsimp [T]; field_simp]
    exact (mul_le_of_le_one_right hc.le ((min_le_left ..).trans r.property.2)).trans hc₁
  have hdepth (w : ℝ) (hw : min (r : ℝ) (t : ℝ) ≤ w) : h ≤ w*L/4 := by
    apply hsmall.trans
    have H := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hm.le (by linarith : c ≤ 1)).trans hw) hL.le
    dsimp only [T]; linarith only [H]
  have h₀ (v : ℝ) (hv : |F 0 0| ≤ A*v^2) : |(realBinaryRow p 0).coeff 0| ≤ A*v^2*h^4 := by
    have he : |F 0 0| = |(realBinaryRow p 0).coeff 0| / h^4 := by
      dsimp only [F]; rw [abs_mul,abs_of_pos (by positivity : 0 < h^0/h^4)]; ring
    exact (div_le_iff₀ (pow_pos hh 4)).mp (he ▸ hv)
  have h₂ (v : ℝ) (i : ℕ) (hv : |F 2 i| ≤ A*v^2) : |(realBinaryRow p 2).coeff i| ≤ A*v^2*h^2 := by
    have he : |F 2 i| = |(realBinaryRow p 2).coeff i| / h^2 := by
      dsimp only [F]; rw [abs_mul,abs_of_pos (by positivity : 0 < h^2/h^4)]; field_simp <;> ring
    exact (div_le_iff₀ (pow_pos hh 2)).mp (he ▸ hv)
  obtain ⟨hbulk,hx,hy⟩ := shallow_fifth_coefficients_of_axis_or_full P hp hh hr ht r.property.2 t.property.2 hA
    (hdepth _ (min_le_left ..)) (hdepth _ (min_le_right ..))
    (h₀ _ (hlo 0 (by decide) 0 (by decide)).2.1) (h₀ _ (hlo 0 (by decide) 0 (by decide)).2.2)
    (h₂ _ 2 (hlo 2 (by decide) 2 (by decide)).2.1) (h₂ _ 0 (hlo 2 (by decide) 0 (by decide)).2.2) h₄r h₄t
  have hPJ : 2048*(2*A+1+P.K) ≤ J := by dsimp only [J]; linarith
  have hAJ : A ≤ J := by dsimp only [J]; linarith
  have hJZ : 3*J ≤ Z := by dsimp only [Z]; linarith
  have hKZ : 8192*P.K ≤ Z := by dsimp only [Z]; linarith
  have hscale : h/T ≤ θ/c := by
    apply (div_le_div_iff₀ hT hc).mpr
    exact (mul_le_mul_of_nonneg_right hs hc.le).trans_eq (by dsimp only [T]; ring)
  refine ⟨hsmall,hTL,shallow_depth_scale P p hh hc hJ.le hb.le r t hr ht (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · apply (mul_le_mul hJZ hscale (div_nonneg hh.le hT.le) hZ.le).trans
    rw [←mul_div_assoc,div_le_iff₀ hc]
    linarith only [hθb]
  · nlinarith only [mul_le_mul_of_nonneg_right hJZ hc.le,hZc]
  · have H' := mul_le_mul hKZ (sq_le hc.le (by linarith)) (sq_nonneg c) hZ.le
    linarith only [H',hZc]
  · intro k hk i hi
    obtain ⟨hg,hr',ht'⟩ := hlo k hk i hi
    exact ⟨hg.trans hAJ,hr'.trans (mul_le_mul_of_nonneg_right hAJ (pow_nonneg hr.le _)),
      ht'.trans (mul_le_mul_of_nonneg_right hAJ (pow_nonneg ht.le _))⟩
  · intro i _
    exact (hbulk i).trans (mul_le_mul_of_nonneg_right hPJ (div_nonneg hh.le hL.le))
  · exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPJ (div_nonneg hh.le hL.le)) hr.le)
  · exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPJ (div_nonneg hh.le hL.le)) ht.le)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
