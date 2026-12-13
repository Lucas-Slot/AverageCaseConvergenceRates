import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalReduction
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalPlanarShift

/-! Local square vectors in physical coordinates. The induction adds one
factor for each eliminated variable and preserves the scalar height. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def LocalSquareFactors {n : ℕ} (f : (Fin n → ℂ) → ℂ) (t h B : ℝ) (m : ℕ) : Prop :=
  ∃ u : Fin m → (Fin n → ℂ) → ℂ,
    (∀ i z, ‖z‖ ≤ t → AnalyticAt ℂ (u i) z ∧ ‖u i z‖^2 ≤ B) ∧
    ∀ x : Fin n → ℝ, ‖x‖ ≤ t → (∀ i, (u i (realSlice x)).im = 0) ∧
      f (realSlice x) + (h : ℂ) = ∑ i, u i (realSlice x)^2

theorem LocalSquareFactors.mono {n m : ℕ} {f : (Fin n → ℂ) → ℂ} {t s h B A : ℝ}
    (H : LocalSquareFactors f t h B m) (hs : s ≤ t) (hB : B ≤ A) : LocalSquareFactors f s h A m := by
  obtain ⟨u,hu,he⟩ := H
  exact ⟨u,fun i z hz ↦ ⟨(hu i z (hz.trans hs)).1,(hu i z (hz.trans hs)).2.trans hB⟩,
    fun x hx ↦ he x (hx.trans hs)⟩

theorem norm_realSlice_eq {n : ℕ} (x : Fin n → ℝ) : ‖realSlice x‖ = ‖x‖ := by
  apply (norm_realSlice_le x).antisymm
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
    simpa only [realSlice, Complex.norm_real] using (norm_le_pi_norm (realSlice x) i)

theorem stopped_planar_factors {K A : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {L : NNReal} {r : ℝ} {f : (Fin 2 → ℂ) → ℂ},
    0 < L → 0 < r → r ≤ (L:ℝ)/2 → StoppingFamily 2 f L K →
    ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt f p 0 →
    (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) i| ≤ (A*r)^(4-i.val)) →
    ∃ m ≤ 7, LocalSquareFactors f (r/4) (C*r^5/L) (B*r^4) m := by
  let F := 4*A^4+2*K
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨C,B,hC,hB,H⟩ := physical_planar_shift (Real.sqrt_nonneg K) (Real.sqrt_nonneg F)
  refine ⟨C,B,hC,hB,?_⟩
  intro L r f hL hr hrL hf p hp hj
  obtain ⟨m,u,hm,hu,he⟩ := H r L hr (by linarith) f hf.analytic
    (by simpa only [Real.sq_sqrt hK] using hf.bound) hf.nonnegative (fun x hx ↦ by
      rw [Real.sq_sqrt hF]
      exact (le_abs_self _).trans (real_stopping_amplitude hL hK hA hr hrL hp hf.analytic.differentiableOn
        hf.bound hj x hx))
  exact ⟨m,hm,u,hu,he⟩

theorem stopped_shift_factors {n : ℕ} {K A : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A)
    {L : NNReal} {r : ℝ} {f : (Fin n → ℂ) → ℂ} (hL : 0 < L) (hr : 0 < r)
    (hrL : r ≤ (L:ℝ)/2) (hf : StoppingFamily n f L K)
    {p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hj : ∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) i| ≤ (A*r)^(4-i.val)) :
    let M := 1+81*(4*A^4+2*K)+164*K
    LocalSquareFactors f (r/4) (2*(M*r^4)) (3*(M*r^4)) 1 := by
  intro M
  have hM : 0 < M := by dsimp [M]; positivity
  let T := closedBall (0 : Fin n → ℂ) (r/4)
  have hi : T ⊆ closedBall 0 L := closedBall_subset_closedBall (by linarith)
  have hb (z) (hz : z ∈ T) : ‖f z‖ ≤ M*r^4 := by
    apply (complex_stopping_amplitude hL hK hA hr hrL hp hf.analytic hf.bound
      (fun x hx ↦ (Complex.nonneg_iff.mp (hf.nonnegative x hx)).2.symm) hj z (mem_closedBall_zero_iff.mp hz)).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 4)
    dsimp [M]; linarith
  obtain ⟨u,hu,he,hn,hreal⟩ := shifted_error_square (mul_pos hM (pow_pos hr 4))
    (fun z hz ↦ hf.analytic z (hi hz)) hb
  refine ⟨fun _ ↦ u,fun _ z hz ↦ ⟨hu z (mem_closedBall_zero_iff.mpr hz),hn z (mem_closedBall_zero_iff.mpr hz)⟩,?_⟩
  intro x hx
  have hz : realSlice x ∈ T := mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)
  exact ⟨fun _ ↦ hreal _ hz (Complex.nonneg_iff.mp (hf.nonnegative x (hx.trans (by linarith)))).2.symm,
    by simpa only [Fin.sum_univ_one] using (he _ hz).symm⟩

theorem positive_physical_factors {n : ℕ} {f : (Fin n → ℂ) → ℂ} {L : NNReal} {K S α M : ℝ}
    (hf : StoppingFamily n f L K) (hS : 0 < S) (hSL : S ≤ L) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : (Fin n → ℂ) → ℂ) (hu : ∀ z ∈ ball 0 α, AnalyticAt ℂ u z ∧
      u z^2 = normalizedResidual f S z ∧ ‖u z‖^2 ≤ M ∧ ((normalizedResidual f S z).im = 0 → (u z).im = 0)) :
    LocalSquareFactors f (S*(α/2)) 0 (S^4*M) 1 := by
  let v (z : Fin n → ℂ) := (S : ℂ)^2 * u (((S⁻¹ : ℝ) : ℂ) • z)
  have hz' (z : Fin n → ℂ) (hz : ‖z‖ ≤ S*(α/2)) : ((S⁻¹ : ℝ) : ℂ) • z ∈ ball 0 α := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
    calc _ ≤ S⁻¹*(S*(α/2)) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hS.le)
         _ = α/2 := by field_simp
         _ < _ := by linarith
  have hv (z : Fin n → ℂ) : normalizedResidual f S (((S⁻¹ : ℝ) : ℂ) • z) = (((S^4)⁻¹:ℝ):ℂ)*f z := by
    simp [normalizedResidual,smul_smul,hS.ne',Complex.real_smul]
  refine ⟨fun _ ↦ v, ?_, ?_⟩
  · intro _ z hz
    obtain ⟨ha,_,hb,_⟩ := hu _ (hz' z hz)
    refine ⟨analyticAt_const.mul (ha.comp (f := fun z : Fin n → ℂ ↦ ((S⁻¹ : ℝ) : ℂ) • z) (by fun_prop)),?_⟩
    change ‖(S : ℂ)^2 * _‖^2 ≤ _
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hS.le,mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left hb (pow_nonneg hS.le 4)
  · intro x hx
    obtain ⟨_,he,_,hreal⟩ := hu _ (hz' (realSlice x) ((norm_realSlice_le x).trans hx))
    have hxL : ‖x‖ ≤ L := hx.trans ((mul_le_of_le_one_right hS.le (by linarith)).trans hSL)
    have hfx := (Complex.nonneg_iff.mp (hf.nonnegative x hxL)).2.symm
    rw [hv] at he hreal
    change (f (realSlice x)).im = 0 at hfx
    have hr := hreal (by simp only [Complex.mul_im,ofReal_im,hfx,mul_zero,zero_mul,add_zero])
    constructor
    · intro _
      change ((S:ℂ)^2 * u (((S⁻¹:ℝ):ℂ) • realSlice x)).im = 0
      rw [← Complex.ofReal_pow,Complex.mul_im,hr]
      simp only [ofReal_im,mul_zero,zero_mul,add_zero]
    · simp only [Fin.sum_univ_one,Complex.ofReal_zero,add_zero,v,mul_pow,he,← pow_mul]
      push_cast
      field_simp [hS.ne']

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
