import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskGrowthCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TranslatedGrowthQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealDiskGrowth
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRescaling

/-! Quadratic growth on one fixed real disk gives exact squares for the
physical planar residual on any prescribed multiple of the target scale. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem normalizedResidual_real {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) (x : Fin n → ℝ) :
    normalizedResidual f r (realSlice x) = (((r^4)⁻¹:ℝ):ℂ)*f (realSlice (r • x)) := by
  have he : (r:ℂ) • realSlice x=realSlice (r • x) := by ext i; simp [realSlice,smul_eq_mul]
  simp only [normalizedResidual,Complex.real_smul,he]

theorem physical_growth_certificate {M A T : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ D C V r₀ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < V ∧ 0 < r₀ ∧ ∀ {r κ : ℝ}, 0 < r → r ≤ r₀ →
      C*r ≤ κ → κ ≤ 1 → ∀ {f : (Fin 2 → ℂ) → ℂ},
      AnalyticOnNhd ℂ f (closedBall 0 1) → (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x)) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ A*r^4) →
      (∃ a : Fin 2 → ℝ, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ D →
        κ*squaredDistance a x ≤ (normalizedResidual f r (realSlice x)).re) →
      ∃ m ≤ 8, LocalSquareFactors f (r*T) 0 (r^4*V) m := by
  let J (b : ℝ) := 2*A+16*(A+2*M^2)*b^2+4*M^2*b^4
  have hJ (b : ℝ) : 0 ≤ J b := by dsimp [J]; positivity
  let b := 2*T+1
  have hb₀ : 0 < b := by dsimp [b]; positivity
  obtain ⟨D,C,V,hD,hC,hV,H⟩ := disk_growth_certificate hT (hJ b)
  let F := Real.sqrt (J (D+1))
  let M' := 4*M
  let E := 162*(2*M'^2+2*(16*M')*(2*F+16*M'))
  let K := 667648*M'^2
  let C' := C*(1+E+K)
  let W := D+b+2
  let r₀ := 1/(32*W)
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hW₀ := zero_lt_one.trans_le hW
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hM' : 0 ≤ M' := by dsimp [M']; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC' : 0 < C' := mul_pos (zero_lt_one.trans_le hC) (by positivity)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  refine ⟨D,C',V,r₀,hD,hC',hV,hr₀,?_⟩
  intro r κ hr hrs hκ hκ' f hf hb hn hval hg
  have hκ₀ := (mul_pos hC' hr).trans_le hκ
  have hWr : W*r ≤ 1/32 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 32*W)).mp hrs
    linarith only [hh]
  have hrW (v : ℝ) (hv : v ≤ W) : v*r ≤ 1/32 :=
    (mul_le_mul_of_nonneg_right hv hr.le).trans hWr
  have hr₁ := hrW 1 hW
  rw [one_mul] at hr₁
  have hBr := hrW b (by dsimp [W]; linarith)
  have hDr := hrW D (by dsimp [W]; linarith)
  have hDr' := hrW (D+1) (by dsimp [W]; linarith)
  have hscaled (x : Fin 2 → ℝ) : ‖r • x‖=r*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hr.le]
  have hnear (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ D) : ‖r • x‖ ≤ 1 := by
    rw [hscaled]
    linarith only [mul_le_mul_of_nonneg_left hx hr.le,hDr]
  have hval' (B : ℝ) (hB : 0 < B) (hBr : B*r ≤ 1/32) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ B*r) :
      (f (realSlice x)).re ≤ J B*r^4 :=
    real_disk_growth (sq_nonneg M) hA hr (by linarith only [hr₁]) hB (by linarith only [hBr]) hf hb hn hval x hx
  obtain ⟨m,hm,Hm⟩ := H (f := normalizedResidual f r) (ε := E*r) (K := K*r) (mul_nonneg hE hr.le)
    (mul_nonneg hK hr.le) hκ₀ hκ' (by dsimp [C'] at hκ; nlinarith only [hκ,mul_nonneg (zero_le_one.trans hC) hr.le])
    (fun z hz ↦ by
      have hh : (r:ℂ) • z ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
        linarith only [mul_le_mul_of_nonneg_left hz hr.le,hDr]
      change AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ (((r^4)⁻¹:ℝ):ℂ)*f ((r:ℂ) • w)) z
      exact analyticAt_const.mul ((hf _ hh).comp (f := fun w : Fin 2 → ℂ ↦ (r:ℂ) • w) (by fun_prop)))
    (fun x hx ↦ by
      rw [normalizedResidual_real,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,
        (Complex.nonneg_iff.mp (hn _ (hnear x hx))).2.symm,mul_zero])
    (fun x hx ↦ by
      rw [normalizedResidual_real,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,← div_eq_inv_mul,div_le_iff₀ (pow_pos hr 4)]
      have h := hval' b hb₀ hBr (r • x) (by rw [hscaled]; dsimp [b]; nlinarith only [mul_le_mul_of_nonneg_left hx hr.le,hr])
      linarith only [h])
    (fun a ha ↦ by
      obtain ⟨Q,hdeg,hl,he⟩ := translated_growth_quartic hM hF hr (by linarith only [hr₁])
        (by linarith only [hDr] : r*D ≤ 1/2) hf hb hn (fun x hx ↦ by
          dsimp only [F]; rw [Real.sq_sqrt (hJ _)]
          exact hval' (D+1) (by linarith only [hD]) hDr' x hx) a ha
      exact ⟨Q,hdeg,hl,fun z hz ↦ he z (by linarith only [mul_le_mul_of_nonneg_left hz hr.le,hDr])⟩) hg
  exact ⟨m,hm,Hm.rescale_quartic hr (fun x _ ↦ by
    simp only [normalizedResidual,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
