import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ElementaryShift

/-! The elementary planar shift at its physical parent scale, including the
transition where the requested radius is comparable to the parent radius. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem planar_shift_unit {M F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ f : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) →
      (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x)) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ F^2*r^4) →
      ∃ (m : ℕ) (u : Fin m → (Fin 2 → ℂ) → ℂ), m ≤ 7 ∧
        (∀ i z, ‖z‖ ≤ r/4 → AnalyticAt ℂ (u i) z ∧ ‖u i z‖^2 ≤ A*r^4) ∧
        (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r/4 → (∀ i, (u i (realSlice x)).im = 0) ∧
          f (realSlice x) + ((C*r^5:ℝ):ℂ) = ∑ i, u i (realSlice x)^2) := by
  obtain ⟨C,A,hC,hA,hCM,H⟩ := elementary_planar_shift hM hF
  refine ⟨C,max A (2*C),hC,hA.trans_le (le_max_left ..),?_⟩
  intro r hr hr' f hf hb hn hval
  by_cases hs : r ≤ 1/4
  · obtain ⟨m,u,hm,hu,he⟩ := H r hr hs f hf hb hn hval
    exact ⟨m,u,hm,fun i z hz ↦ ⟨(hu i z hz).1,(hu i z hz).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le 4))⟩,he⟩
  let δ := C*r^5/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbound : M^2 ≤ δ := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) (le_of_not_ge hs) 5
    norm_num at hh
    dsimp [δ]
    linarith [mul_le_mul_of_nonneg_left hh hC.le]
  let T := closedBall (0 : Fin 2 → ℂ) (r/4)
  have hsub : T ⊆ closedBall 0 1 := closedBall_subset_closedBall (by linarith)
  obtain ⟨v,hv,he,hvB,hvR⟩ := shifted_error_square hδ (fun z hz ↦ hf z (hsub hz))
    (fun z hz ↦ (hb z (hsub hz)).trans hbound)
  refine ⟨1,fun _ ↦ v,by decide,?_,?_⟩
  · intro _ z hz
    have hz' : z ∈ T := mem_closedBall_zero_iff.mpr hz
    refine ⟨hv z hz', (hvB z hz').trans ?_⟩
    have hpow : r^5 ≤ r^4 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr'
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le 4))
    dsimp [δ]
    nlinarith [mul_le_mul_of_nonneg_left hpow hC.le,mul_nonneg hC.le (pow_nonneg hr.le 4)]
  · intro x hx
    have hz : realSlice x ∈ T := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
    refine ⟨fun _ ↦ hvR _ hz (Complex.nonneg_iff.mp (hn x (hx.trans (by linarith)))).2.symm,?_⟩
    simp only [Fin.sum_univ_one]
    rw [he _ hz, show 2*δ=C*r^5 by dsimp [δ]; ring]

private theorem realSlice_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    realSlice (a • x) = (a:ℂ) • realSlice x := by ext i <;> simp [realSlice,smul_eq_mul]

/-- At physical scale `r` with parent radius `L`, the additive height is
`C r⁵ / L`. The seven factors are analytic on the entire quarter cap, and
their squared amplitudes are bounded by a uniform multiple of `r⁴`. -/
theorem physical_planar_shift {M F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (r L : ℝ), 0 < r → r ≤ L →
      ∀ f : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ f (closedBall 0 L) →
      (∀ z ∈ closedBall 0 L, ‖f z‖ ≤ M^2*L^4) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ L → 0 ≤ f (realSlice x)) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ F^2*r^4) →
      ∃ (m : ℕ) (u : Fin m → (Fin 2 → ℂ) → ℂ), m ≤ 7 ∧
        (∀ i z, ‖z‖ ≤ r/4 → AnalyticAt ℂ (u i) z ∧ ‖u i z‖^2 ≤ A*r^4) ∧
        (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r/4 → (∀ i, (u i (realSlice x)).im = 0) ∧
          f (realSlice x) + ((C*r^5/L:ℝ):ℂ) = ∑ i, u i (realSlice x)^2) := by
  obtain ⟨C,A,hC,hA,H⟩ := planar_shift_unit hM hF
  refine ⟨C,A,hC,hA,?_⟩
  intro r L hr hrL f hf hb hn hval
  have hL := hr.trans_le hrL
  let g (z : Fin 2 → ℂ) := (((L^4)⁻¹:ℝ):ℂ)*f ((L:ℂ) • z)
  have hnL (x : Fin 2 → ℝ) :
      ‖L • x‖ = L*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hL.le]
  have hball {z : Fin 2 → ℂ} (hz : z ∈ closedBall 0 1) : (L:ℂ) • z ∈ closedBall 0 L := by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hL.le]
    exact mul_le_of_le_one_right hL.le (mem_closedBall_zero_iff.mp hz)
  have hgb (z) (hz : z ∈ closedBall 0 1) : ‖g z‖ ≤ M^2 := by
    rw [show ‖g z‖ = (L^4)⁻¹*‖f ((L:ℂ) • z)‖ by simp [g,norm_mul,Real.norm_of_nonneg hL.le]]
    exact (mul_le_mul_of_nonneg_left (hb _ (hball hz)) (by positivity)).trans_eq (by field_simp [hL.ne'])
  have hreal (x : Fin 2 → ℝ) : g (realSlice x) = (((L^4)⁻¹:ℝ):ℂ)*f (realSlice (L • x)) := by
    rw [realSlice_smul]
  have hgn (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) : 0 ≤ g (realSlice x) := by
    rw [hreal]
    apply mul_nonneg (by exact_mod_cast (inv_nonneg.mpr (pow_nonneg hL.le 4))) (hn _ _)
    rw [hnL]; exact mul_le_of_le_one_right hL.le hx
  have hgv (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ r/L) : (g (realSlice x)).re ≤ F^2*(r/L)^4 := by
    have hx' : ‖L • x‖ ≤ r := by rw [hnL,mul_comm]; exact (le_div_iff₀ hL).mp hx
    rw [hreal,Complex.mul_re]
    simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left (hval _ hx') (by positivity)).trans_eq (by field_simp <;> ring)
  obtain ⟨m,v,hm,hv,he⟩ := H (r/L) (div_pos hr hL) ((div_le_one hL).mpr hrL) g
    (fun z hz ↦ analyticAt_const.mul ((hf _ (hball hz)).comp (f := fun z : Fin 2 → ℂ ↦ (L:ℂ) • z) (by fun_prop)))
    hgb hgn hgv
  let u (i : Fin m) (z : Fin 2 → ℂ) := ((L:ℂ)^2)*v i (((L⁻¹:ℝ):ℂ) • z)
  have hnorm (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r/4) : ‖((L⁻¹:ℝ):ℂ) • z‖ ≤ (r/L)/4 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hL.le)).trans_eq (by ring)
  refine ⟨m,u,hm,?_,?_⟩
  · intro i z hz
    obtain ⟨ha,hb'⟩ := hv i _ (hnorm z hz)
    refine ⟨analyticAt_const.mul (ha.comp (f := fun z : Fin 2 → ℂ ↦ ((L⁻¹:ℝ):ℂ) • z) (by fun_prop)),?_⟩
    rw [show ‖u i z‖^2 = L^4*‖v i (((L⁻¹:ℝ):ℂ) • z)‖^2 by
      simp only [u,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hL.le]; ring]
    exact (mul_le_mul_of_nonneg_left hb' (pow_nonneg hL.le 4)).trans_eq (by field_simp <;> ring)
  · intro x hx
    have hx' : ‖L⁻¹ • x‖ ≤ (r/L)/4 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hL.le)).trans_eq (by ring)
    obtain ⟨hreal',he'⟩ := he (L⁻¹ • x) hx'
    rw [hreal,smul_smul,mul_inv_cancel₀ hL.ne',one_smul] at he'
    simp only [realSlice_smul] at he' hreal'
    constructor
    · intro i
      simp only [u, ← Complex.ofReal_pow, Complex.mul_im,ofReal_re,ofReal_im,hreal',mul_zero,zero_mul,add_zero]
    · have hscale := congrArg (fun z : ℂ ↦ (L:ℂ)^4*z) he'
      change _ = ∑ i, (((L:ℂ)^2)*_)^2
      simp_rw [mul_pow,← pow_mul]
      rw [← Finset.mul_sum,← hscale]
      push_cast
      field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
