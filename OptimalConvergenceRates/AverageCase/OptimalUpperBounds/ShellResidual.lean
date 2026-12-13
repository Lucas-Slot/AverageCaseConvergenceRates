import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledPlanarResidual
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! All witnesses in the same shell are compared in common soft length
and objective units. The resulting target disk is independent of the witness. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shellResidual (a l γ : ℝ) (b : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (((a/l)^4 : ℝ) : ℂ) * b (((γ*l/a : ℝ) : ℂ) • z)

theorem realSlice_scale {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : ((a : ℂ) • realSlice x) = realSlice (a • x) := by
  ext i
  simp [realSlice,smul_eq_mul]

theorem shellResidual_real (a l γ : ℝ) (b : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℝ) :
    (shellResidual a l γ b (realSlice x)).re = (a/l)^4*(b (realSlice ((γ*l/a) • x))).re := by
  rw [shellResidual,realSlice_scale,←Complex.real_smul,Complex.smul_re]
  rfl

theorem SampledPlanarResidual.shell_bounds {h d : ℕ} {F : Form ((3+h)+1) (2*d)} {p : Fin (3+h) → ℝ}
    {U : ChartFrame (3+h)} {P : StoppingInput (3+h)} {a δ : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {c B R t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) (hγt : γ < t) (hla : l ≤ a) (hal : a ≤ 2*l) (hM : 0 ≤ M) :
    let b := shellResidual a l γ S.b
    let r := P.r/(γ*l)
    AnalyticOnNhd ℂ b (closedBall 0 1) ∧ (∀ z ∈ closedBall 0 1, ‖b z‖ ≤ 16*M) ∧
      (∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 → 0 ≤ b (realSlice u)) ∧
      (∀ u : Fin 2 → ℝ, ‖u‖ ≤ r → (b (realSlice u)).re ≤ (V*γ^4)*r^4) := by
  intro b r
  let k := γ*l/a
  let m := (a/l)^4
  have hk : 0 < k := by dsimp [k]; positivity
  have hm : 0 ≤ m := pow_nonneg (div_nonneg ha.le hl.le) _
  have hm₁ : m ≤ 16 := by
    exact (pow_le_pow_left₀ (div_nonneg ha.le hl.le) ((div_le_iff₀ hl).mpr hal) 4).trans_eq (by norm_num)
  have hkγ : k ≤ γ := (div_le_iff₀ ha).mpr (mul_le_mul_of_nonneg_left hla hγ.le)
  have hmap (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ 1) : ((k : ℂ) • z) ∈ ball 0 t := by
    rw [mem_ball_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    exact ((mul_le_of_le_one_right hk.le hz).trans hkγ).trans_lt hγt
  have hrk : k*r = P.r/a := by dsimp [k,r]; field_simp
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    exact analyticAt_const.mul ((S.analytic_section _ (hmap z (mem_closedBall_zero_iff.mp hz))).comp
      (f := fun z : Fin 2 → ℂ ↦ (k : ℂ) • z) (by fun_prop))
  · intro z hz
    change ‖(m : ℂ)*S.b ((k : ℂ) • z)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm]
    exact mul_le_mul hm₁ (S.section_bound _ (hmap z (mem_closedBall_zero_iff.mp hz))) (norm_nonneg _) (by norm_num)
  · intro x hx
    change 0 ≤ (m : ℂ)*S.b ((k : ℂ) • realSlice x)
    rw [realSlice_scale,←Complex.real_smul]
    apply smul_nonneg hm (S.nonnegative _ ?_)
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    exact ((mul_le_of_le_one_right hk.le hx).trans hkγ).trans_lt hγt
  · intro x hx
    rw [show (b (realSlice x)).re = _ from shellResidual_real ..]
    have hn : ‖k • x‖ ≤ P.r/a := by
      rw [norm_smul,Real.norm_of_nonneg hk.le,←hrk]
      exact mul_le_mul_of_nonneg_left hx hk.le
    apply (mul_le_mul_of_nonneg_left (S.small_value _ hn) hm).trans_eq
    dsimp only [r,m]
    field_simp

theorem LocalSquareFactors.reflect {n k : ℕ} {f : (Fin n → ℂ) → ℂ} {s η C : ℝ}
    (H : LocalSquareFactors (fun z ↦ f (-z)) s η C k) : LocalSquareFactors f s η C k := by
  obtain ⟨v,hv,hs⟩ := H
  refine ⟨fun i z ↦ v i (-z),?_,?_⟩
  · intro i z hz
    have H := hv i (-z) (by rwa [norm_neg])
    exact ⟨H.1.comp (f := fun u ↦ -u) analyticAt_id.neg,H.2⟩
  · intro x hx
    have he : realSlice (-x) = -realSlice x := by ext i; simp [realSlice]
    simpa only [he,neg_neg] using hs (-x) (by rwa [norm_neg])

theorem SampledPlanarResidual.shell_lift {h d : ℕ} {F : Form ((3+h)+1) (2*d)} {p : Fin (3+h) → ℝ}
    {U : ChartFrame (3+h)} {P : StoppingInput (3+h)} {a δ : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {c B R t H J M Q V : ℝ} (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) {C : ℝ} {k : ℕ} :
    let r := P.r/(γ*l)
    let m := 2/(δ^2*a^4)
    LocalSquareFactors (fun z ↦ shellResidual a l γ S.b (-z)) (r*Q) 0 C k →
      LocalSquareFactors P.f (pathRadiusFraction c (3+h)*P.r) 0
        (max (2*B) (m⁻¹*max (((a/l)^4)⁻¹*C) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  intro r m hf
  let k₀ := γ*l/a
  have hk : 0 < k₀ := by dsimp [k₀]; positivity
  have hm : (a/l)^4 ≠ 0 := by positivity
  have hh := hf.reflect.rescale_amplitude hk (inv_nonneg.mpr (le_of_lt (by positivity : 0 < (a/l)^4)))
    (f := S.b) (by
      intro x hx
      rw [shellResidual,realSlice_scale,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hm),one_mul])
  have hr : k₀*(r*Q) = Q*(P.r/a) := by dsimp [k₀,r]; field_simp <;> ring
  rw [hr,mul_zero] at hh
  simpa only [mul_zero] using S.lift_factors hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
